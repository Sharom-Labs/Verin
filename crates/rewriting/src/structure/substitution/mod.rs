//! `substitute` and `substitute_exact`: replacing parts of an expression,
//! simultaneously, and rebuilding through construction.
//!
//! Each distinct node is rebuilt at most once (memoized by handle), and a
//! node none of whose parts changed is returned as it is, without
//! construction, so the cost is one visit per distinct node plus one
//! construction per changed node.

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, IdMap, IdSet, NodeView, Truth};

use super::Heads;
use super::free_symbols::collect;

/// `e` with every key of `replacements` replaced by its value, all at once
/// (`{x: y, y: x}` swaps). Keys are symbols or calls of undefined
/// functions such as `f(t)` or of their derivatives (`f′(t)`), for which
/// literal and algebraic matching agree; other keys raise, pointing to
/// [`substitute_exact`]. A call is replaced as a whole: `f(t)` is not part
/// of `f′(t)`. Symbols a `for_all` or `exists` binds are not replaced
/// inside it.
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
/// rebuilt through construction. Symbols a `for_all` or `exists` binds
/// are not replaced inside it.
pub fn substitute_exact(
    ctx: &Ctx<'_>,
    e: Expr,
    replacements: &[(Expr, Expr)],
) -> Result<Expr, Error> {
    let mut map = IdMap::default();
    for &(key, value) in replacements {
        if map.insert(key, value).is_some() {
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
        heads: Heads::of(ctx)?,
        names_head: ctx.registry().function(crate::binder::NAMES),
        memo: map.clone(),
        map,
    }
    .run(e)
}

fn invalid(message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "replacements".into(),
        },
        message,
    )
}

struct Rebuild<'c, 'w> {
    ctx: &'c Ctx<'w>,
    heads: Heads,
    names_head: Option<verin_kernel::FunctionId>,
    // Seed the memo with replacements. Keep the original map separately
    // for binders, which start a new memo with only the visible keys.
    map: IdMap<Expr, Expr>,
    memo: IdMap<Expr, Expr>,
}

impl Rebuild<'_, '_> {
    fn run(&mut self, e: Expr) -> Result<Expr, Error> {
        if let Some(&done) = self.memo.get(&e) {
            return Ok(done);
        }
        if (self.memo.len() - self.map.len()).is_multiple_of(1024) {
            self.ctx.check()?;
        }
        let ctx = self.ctx;
        let result = match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments: [value, names @ ..],
            } if Some(function) == self.names_head => {
                let updated = self.run(*value)?;
                if updated == *value {
                    e
                } else {
                    crate::binder::with_names(ctx, updated, names)?
                }
            }
            NodeView::Call {
                function,
                arguments,
            } if self.heads.is_binder(function) => self.binder(e, function, arguments)?,
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Piecewise.id() => {
                self.ctx.rebuild_piecewise(e, arguments, |item, direct| {
                    if direct {
                        Ok(self.map.get(&item).copied())
                    } else {
                        self.run(item).map(Some)
                    }
                })?
            }
            NodeView::Call {
                function,
                arguments,
            } => match self.all(arguments)? {
                Some(new) => ctx.construct(function, &new)?,
                None => e,
            },
            NodeView::Apply { head, arguments } => {
                let new_head = self.run(head)?;
                match (self.all(arguments)?, new_head == head) {
                    (None, true) => e,
                    (Some(new), _) => ctx.apply(new_head, &new)?,
                    (None, false) => ctx.apply(new_head, arguments)?,
                }
            }
            NodeView::Guarded { value, conditions } => {
                // An instantiated guard can prove that the value does not
                // exist here. Decide only changed predicates; retain all
                // unknowns and do not enter a value behind a false guard.
                let rebuilt = self.all(conditions)?;
                let mut kept = Vec::new();
                if let Some(rebuilt) = &rebuilt {
                    for (&condition, &previous) in rebuilt.iter().zip(conditions) {
                        if condition == previous {
                            kept.push(condition);
                            continue;
                        }
                        match verin_core_functions::decide(ctx, condition)? {
                            Truth::True => {}
                            Truth::False => {
                                return Err(Error::new(
                                    ErrorKind::Undefined {
                                        condition: Some(condition),
                                    },
                                    "the substituted value's condition is false",
                                ));
                            }
                            Truth::Unknown | Truth::UnknownWith(_) => kept.push(condition),
                        }
                    }
                }
                let new_value = self.run(value)?;
                if rebuilt.is_some() {
                    ctx.guarded(new_value, &kept)?
                } else if new_value == value {
                    e
                } else {
                    ctx.guarded(new_value, conditions)?
                }
            }
            NodeView::Lambda { arity, body } => {
                let new_body = self.run(body)?;
                if new_body == body {
                    e
                } else {
                    ctx.lambda(arity, new_body)?
                }
            }
            NodeView::Operator {
                name: None,
                formula,
            } => {
                let new = self.run(formula)?;
                if new == formula {
                    e
                } else {
                    ctx.restore_operator(None, new)?
                }
            }
            NodeView::Pending(_) => {
                let forced = ctx.force(e)?;
                let new = self.run(forced)?;
                if new == forced { e } else { new }
            }
            NodeView::Operator { .. }
            | NodeView::Integer(_)
            | NodeView::Rational(_)
            | NodeView::Symbol(_)
            | NodeView::Function(_)
            | NodeView::Slot(_) => e,
        };
        self.memo.insert(e, result);
        Ok(result)
    }

    /// The parts rebuilt, or `None` when none changed.
    fn all(&mut self, parts: &[Expr]) -> Result<Option<Vec<Expr>>, Error> {
        for (index, &part) in parts.iter().enumerate() {
            let new = self.run(part)?;
            if new != part {
                let mut rebuilt = Vec::with_capacity(parts.len());
                rebuilt.extend_from_slice(&parts[..index]);
                rebuilt.push(new);
                for &rest in &parts[index + 1..] {
                    rebuilt.push(self.run(rest)?);
                }
                return Ok(Some(rebuilt));
            }
        }
        Ok(None)
    }

    /// `for_all(x, body)`: replaces inside the body except for the bound
    /// symbols, and raises where a value would capture a bound symbol.
    fn binder(
        &mut self,
        e: Expr,
        function: verin_kernel::FunctionId,
        arguments: &[Expr],
    ) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let Some((&body, bound)) = arguments.split_last() else {
            return Ok(e);
        };
        let bound: IdSet<Expr> = bound.iter().copied().collect();
        let mut used = IdSet::default();
        collect(ctx, self.heads, body, &mut used)?;
        let mut inner = IdMap::default();
        for (&key, &value) in &self.map {
            if bound.contains(&key) {
                continue;
            }
            if may_occur(ctx, key, &used)? {
                let mut free = IdSet::default();
                collect(ctx, self.heads, value, &mut free)?;
                if free.iter().any(|symbol| bound.contains(symbol)) {
                    return Err(invalid(
                        "a replacement value mentions a symbol that for_all or exists binds where it would be put; rename the bound symbol first",
                    ));
                }
            }
            inner.insert(key, value);
        }
        let mut rebuild = Rebuild {
            ctx,
            heads: self.heads,
            names_head: self.names_head,
            memo: inner.clone(),
            map: inner,
        };
        let new_body = rebuild.run(body)?;
        if new_body == body {
            return Ok(e);
        }
        let mut new = arguments.to_vec();
        if let Some(last) = new.last_mut() {
            *last = new_body;
        }
        ctx.construct(function, &new)
    }
}

/// Whether `key` may occur in `body`: a symbol key by the body's free
/// symbols, any other key conservatively.
fn may_occur(ctx: &Ctx<'_>, key: Expr, used: &IdSet<Expr>) -> Result<bool, Error> {
    Ok(match ctx.view(key)? {
        NodeView::Symbol(_) => used.contains(&key),
        _ => true,
    })
}
