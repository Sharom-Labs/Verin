//! `substitute` and `substitute_exact`: replacing parts of an expression,
//! simultaneously, and rebuilding through construction.
//!
//! Each distinct node is rebuilt at most once (memoized by handle), and a
//! node none of whose parts changed is returned as it is, without
//! construction, so the cost is one visit per distinct node plus one
//! construction per changed node. Under calls that bind symbols, a node is
//! visited once for each distinct effect they have on the replacements
//! (see `scope`).

mod scope;

use verin_kernel::{
    ArgumentScope, BuiltinFunction, Ctx, Error, ErrorKind, Expr, IdMap, NodeView, SymbolScope,
    Truth,
};

use scope::Scopes;

/// `e` with every key of `replacements` replaced by its value, all at once
/// (`{x: y, y: x}` swaps). Keys are symbols or calls of undefined
/// functions such as `f(t)` or of their derivatives (`f′(t)`), for which
/// literal and algebraic matching agree; other keys raise, pointing to
/// [`substitute_exact`]. A call is replaced as a whole: `f(t)` is not part
/// of `f′(t)`. Where a call binds a symbol (`for_all(x, …)`, `limit(e, x,
/// to)`), that symbol and calls that mention it, such as `f(x)`, are not
/// the ones outside and stay; a value that would be captured there raises.
pub fn substitute(ctx: &Ctx<'_>, e: Expr, replacements: &[(Expr, Expr)]) -> Result<Expr, Error> {
    for &(key, _) in replacements {
        let allowed = match ctx.view(key)? {
            NodeView::Symbol(_) => true,
            NodeView::Apply { head, .. } => is_function_head(ctx, head)?,
            _ => false,
        };
        if !allowed {
            return Err(invalid(
                "substitute replaces symbols and calls of undefined functions such as f(t); to replace other parts literally, use substitute_exact",
            ));
        }
    }
    substitute_exact(ctx, e, replacements)
}

/// A symbol applied as a function, or a derivative of one
/// (`derivative_of(f, i)`, registered by calculus).
fn is_function_head(ctx: &Ctx<'_>, head: Expr) -> Result<bool, Error> {
    let derivative_of = ctx.registry().function("derivative_of");
    let mut current = head;
    loop {
        match ctx.view(current)? {
            NodeView::Symbol(_) => return Ok(true),
            NodeView::Call {
                function,
                arguments: &[inner, _],
            } if Some(function) == derivative_of => current = inner,
            _ => return Ok(false),
        }
    }
}

/// `e` with every occurrence of each key of `replacements` (an exact
/// subexpression, compared as a node) replaced by its value, all at once,
/// rebuilt through construction. Bound symbols are treated as in
/// [`substitute`].
pub fn substitute_exact(
    ctx: &Ctx<'_>,
    e: Expr,
    replacements: &[(Expr, Expr)],
) -> Result<Expr, Error> {
    let mut map = IdMap::default();
    for (index, &(key, _)) in replacements.iter().enumerate() {
        if map.insert(key, index).is_some() {
            return Err(invalid(
                "a part appears twice among the replacements; give each part one value",
            ));
        }
    }
    if map.is_empty() {
        return Ok(e);
    }
    Rebuild {
        ctx,
        names_head: ctx.registry().function(crate::binder::NAMES),
        scopes: Scopes::new(ctx, replacements, map),
        visited: 0,
    }
    .run(e, 0)
}

fn invalid(message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "replacements".into(),
        },
        message,
    )
}

struct Rebuild<'r, 'c, 'w> {
    ctx: &'c Ctx<'w>,
    names_head: Option<verin_kernel::FunctionId>,
    scopes: Scopes<'r, 'c, 'w>,
    visited: u32,
}

impl Rebuild<'_, '_, '_> {
    /// `e`, which stands in the scope numbered `scope`, rebuilt.
    fn run(&mut self, e: Expr, scope: usize) -> Result<Expr, Error> {
        if let Some(done) = self.scopes.done(e, scope)? {
            return Ok(done);
        }
        if self.visited.is_multiple_of(1024) {
            self.ctx.check()?;
        }
        self.visited = self.visited.wrapping_add(1);
        let ctx = self.ctx;
        let result = match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments: [value, names @ ..],
            } if Some(function) == self.names_head => {
                let updated = self.run(*value, scope)?;
                if updated == *value {
                    e
                } else {
                    crate::binder::with_names(ctx, updated, names)?
                }
            }
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Piecewise.id() => {
                self.ctx.rebuild_piecewise(e, arguments, |item, direct| {
                    if direct {
                        self.scopes.replacement(item, scope)
                    } else {
                        self.run(item, scope).map(Some)
                    }
                })?
            }
            NodeView::Call {
                function,
                arguments,
            } => match ctx.symbol_scope(function, arguments)? {
                Some(binds) => self.binder(e, function, arguments, binds, scope)?,
                None => match self.all(arguments, scope)? {
                    Some(new) => ctx.construct(function, &new)?,
                    None => e,
                },
            },
            NodeView::Apply { head, arguments } => {
                let new_head = self.run(head, scope)?;
                match (self.all(arguments, scope)?, new_head == head) {
                    (None, true) => e,
                    (Some(new), _) => ctx.apply(new_head, &new)?,
                    (None, false) => ctx.apply(new_head, arguments)?,
                }
            }
            NodeView::Guarded { value, conditions } => {
                // An instantiated guard can prove that the value does not
                // exist here. Decide only changed predicates; retain all
                // unknowns and do not enter a value behind a false guard.
                let rebuilt = self.all(conditions, scope)?;
                let mut kept = Vec::new();
                if let Some(rebuilt) = &rebuilt {
                    for (&condition, &previous) in rebuilt.iter().zip(conditions) {
                        if condition == previous {
                            kept.push(condition);
                            continue;
                        }
                        match verin_core_functions::decide(ctx, condition)? {
                            // True only where it is defined: `1/a ≠ 0`
                            // still needs `a ≠ 0`.
                            Truth::True
                                if verin_core_functions::condition_is_total(ctx, condition)? => {}
                            Truth::False => {
                                return Err(Error::new(
                                    ErrorKind::Undefined {
                                        condition: Some(condition),
                                    },
                                    "the substituted value's condition is false",
                                ));
                            }
                            _ => kept.push(condition),
                        }
                    }
                }
                let new_value = self.run(value, scope)?;
                if rebuilt.is_some() {
                    ctx.guarded(new_value, &kept)?
                } else if new_value == value {
                    e
                } else {
                    ctx.guarded(new_value, conditions)?
                }
            }
            NodeView::Lambda { arity, body } => {
                let new_body = self.run(body, scope)?;
                if new_body == body {
                    e
                } else {
                    ctx.lambda(arity, new_body)?
                }
            }
            // An operator is its formula; one with a part replaced is
            // another operator, without the name.
            NodeView::Operator { formula, .. } => {
                let new = self.run(formula, scope)?;
                if new == formula {
                    e
                } else {
                    ctx.restore_operator(None, new)?
                }
            }
            NodeView::Pending(_) => {
                let forced = ctx.force(e)?;
                let new = self.run(forced, scope)?;
                if new == forced { e } else { new }
            }
            NodeView::Integer(_)
            | NodeView::Rational(_)
            | NodeView::Symbol(_)
            | NodeView::Function(_)
            | NodeView::Slot(_) => e,
        };
        self.scopes.finish(e, scope, result);
        Ok(result)
    }

    /// The parts rebuilt, or `None` when none changed.
    fn all(&mut self, parts: &[Expr], scope: usize) -> Result<Option<Vec<Expr>>, Error> {
        for (index, &part) in parts.iter().enumerate() {
            let new = self.run(part, scope)?;
            if new != part {
                let mut rebuilt = Vec::with_capacity(parts.len());
                rebuilt.extend_from_slice(&parts[..index]);
                rebuilt.push(new);
                for &rest in &parts[index + 1..] {
                    rebuilt.push(self.run(rest, scope)?);
                }
                return Ok(Some(rebuilt));
            }
        }
        Ok(None)
    }

    /// A call that binds symbols.
    fn binder(
        &mut self,
        e: Expr,
        function: verin_kernel::FunctionId,
        arguments: &[Expr],
        binds: SymbolScope<'_>,
        scope: usize,
    ) -> Result<Expr, Error> {
        let inner = self.scopes.enter(scope, binds, arguments)?;
        let mut new = Vec::with_capacity(arguments.len());
        for (index, &argument) in arguments.iter().enumerate() {
            let outside = binds.argument(index) == ArgumentScope::Outside;
            new.push(self.run(argument, if outside { scope } else { inner })?);
        }
        if new == arguments {
            Ok(e)
        } else {
            self.ctx.construct(function, &new)
        }
    }
}
