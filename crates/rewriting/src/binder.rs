//! Abstract and instantiate discrete indices using lexical slots. The
//! domain argument of a nested sum is *outside* its own binder.

use verin_kernel::{ArgumentScope, BINDER_NAMES, Ctx, Error, ErrorKind, Expr, IdMap, NodeView};

/// Abstracts the given symbols into a canonical lexical lambda.
pub fn abstract_body(ctx: &Ctx<'_>, body: Expr, variables: &[Expr]) -> Result<Expr, Error> {
    let arity =
        u32::try_from(variables.len()).map_err(|_| invalid("variables", "too many indices"))?;
    let mut abstraction = Abstraction {
        ctx,
        scopes: vec![variables.iter().copied().map(Some).collect()],
        memo: IdMap::default(),
    };
    let body = abstraction.walk(body, 0, 0)?;
    ctx.lambda(arity, body)
}

/// Whether a small scalar expression contains no lexical slots. Decline
/// nested binders and opaque nodes rather than walking or forcing them.
#[doc(hidden)]
pub fn slotless_scalar(ctx: &Ctx<'_>, expression: Expr) -> Result<bool, Error> {
    fn walk(ctx: &Ctx<'_>, e: Expr, fuel: &mut u8) -> Result<bool, Error> {
        if *fuel == 0 {
            return Ok(false);
        }
        *fuel -= 1;
        Ok(match ctx.view(e)? {
            NodeView::Integer(_) | NodeView::Rational(_) | NodeView::Symbol(_) => true,
            NodeView::Call { arguments, .. } => {
                for &arg in arguments {
                    if !walk(ctx, arg, fuel)? {
                        return Ok(false);
                    }
                }
                true
            }
            _ => false,
        })
    }
    walk(ctx, expression, &mut 32)
}

/// Specializes a lexical lambda. Lifts the values' free slots and refuses
/// a value that a call binding symbols would capture, as every application
/// does.
pub fn instantiate(ctx: &Ctx<'_>, lambda: Expr, values: &[Expr]) -> Result<Expr, Error> {
    let NodeView::Lambda { arity, body } = ctx.view(lambda)? else {
        return Err(invalid("variables", "expected a bound summand or factor"));
    };
    if arity as usize != values.len() {
        return Err(invalid("over", "each point must give one value per index"));
    }
    ctx.instantiate_body(body, values)
}

/// Replaces variables by the slots of a lambda put around the expression,
/// and moves its free slots past them.
struct Abstraction<'c, 'w> {
    ctx: &'c Ctx<'w>,
    /// The variables as each scope met so far sees them: `None` where a
    /// call binds the same symbol. The numbering of the others stays.
    scopes: Vec<Vec<Option<Expr>>>,
    memo: IdMap<(Expr, u32, u32), Expr>,
}

impl Abstraction<'_, '_> {
    /// `depth` counts the slots bound between the lambda and `e`.
    fn walk(&mut self, e: Expr, scope: usize, depth: u32) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let key = (e, scope as u32, depth);
        if let Some(&done) = self.memo.get(&key) {
            return Ok(done);
        }
        if self.memo.len().is_multiple_of(256) {
            ctx.check()?;
        }
        let plus = |a: u32, b: u32| {
            a.checked_add(b)
                .ok_or_else(|| invalid("variables", "too many nested indices"))
        };
        let result = match ctx.view(e)? {
            NodeView::Symbol(_) => match self.scopes[scope].iter().position(|&v| v == Some(e)) {
                Some(index) => ctx.slot(plus(depth, index as u32)?)?,
                None => e,
            },
            NodeView::Slot(slot) if slot >= depth => {
                ctx.slot(plus(slot, self.scopes[scope].len() as u32)?)?
            }
            NodeView::Lambda { arity, body } => {
                let new = self.walk(body, scope, plus(depth, arity)?)?;
                if new == body {
                    e
                } else {
                    ctx.lambda(arity, new)?
                }
            }
            NodeView::Call {
                function,
                arguments,
            } => {
                if let Some((value, _)) = names(ctx, e)? {
                    self.walk(value, scope, depth)?
                } else {
                    let mut new = Vec::with_capacity(arguments.len());
                    let binds = ctx.symbol_scope(function, arguments)?;
                    let inner = match binds {
                        Some(binds) if !binds.depends_on_bound() => {
                            self.enter(scope, binds.bound())
                        }
                        _ => scope,
                    };
                    for (index, &argument) in arguments.iter().enumerate() {
                        let outside = binds
                            .is_some_and(|binds| binds.argument(index) == ArgumentScope::Outside);
                        let scope = if outside { scope } else { inner };
                        new.push(self.walk(argument, scope, depth)?);
                    }
                    if new == arguments {
                        e
                    } else {
                        ctx.construct(function, &new)?
                    }
                }
            }
            NodeView::Apply { head, arguments } => {
                let new_head = self.walk(head, scope, depth)?;
                let new = self.all(arguments, scope, depth)?;
                if new_head == head && new == arguments {
                    e
                } else {
                    ctx.apply(new_head, &new)?
                }
            }
            NodeView::Guarded { value, conditions } => {
                let new_value = self.walk(value, scope, depth)?;
                let new = self.all(conditions, scope, depth)?;
                if new_value == value && new == conditions {
                    e
                } else {
                    ctx.guarded(new_value, &new)?
                }
            }
            NodeView::Pending(_) => self.walk(ctx.force(e)?, scope, depth)?,
            // An operator is its formula; one that depends on a variable is
            // another operator, without the name.
            NodeView::Operator { formula, .. } => {
                let new = self.walk(formula, scope, depth)?;
                if new == formula {
                    e
                } else {
                    ctx.restore_operator(None, new)?
                }
            }
            _ => e,
        };
        self.memo.insert(key, result);
        Ok(result)
    }

    fn all(&mut self, parts: &[Expr], scope: usize, depth: u32) -> Result<Vec<Expr>, Error> {
        parts
            .iter()
            .map(|&part| self.walk(part, scope, depth))
            .collect()
    }

    /// The scope inside a call that binds the symbols `bound`.
    fn enter(&mut self, scope: usize, bound: &[Expr]) -> usize {
        let visible = |v: &Option<Expr>| v.filter(|v| !bound.contains(v));
        if self.scopes[scope].iter().all(|v| visible(v) == *v) {
            return scope;
        }
        let inner: Vec<_> = self.scopes[scope].iter().map(visible).collect();
        if let Some(known) = self.scopes.iter().position(|known| *known == inner) {
            return known;
        }
        self.scopes.push(inner);
        self.scopes.len() - 1
    }
}

fn invalid(parameter: &str, message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}

pub(crate) const NAMES: &str = BINDER_NAMES;

/// Register a presentation view, distinct from the canonical lexical value.
pub fn register_names(
    builder: &mut verin_kernel::RegistryBuilder,
) -> Result<(), verin_kernel::RegistrationError> {
    builder.function(verin_kernel::FunctionDescriptor {
        name: NAMES.into(),
        decorations: Default::default(),
        arity: None,
        properties: verin_kernel::FunctionProperties {
            holds_arguments: true,
            keeps_argument_guards: true,
            ..Default::default()
        },
        construct: Some(|call| match call.arguments() {
            [_, one, rest @ ..]
                if std::iter::once(one)
                    .chain(rest)
                    .all(|&e| matches!(call.ctx().view(e), Ok(NodeView::Symbol(_)))) =>
            {
                Ok(verin_kernel::RuleOutcome::Keep)
            }
            _ => Err(invalid("variables", "presentation names must be symbols")),
        }),
        facts: Some(|ctx, _, args| {
            let mut facts = ctx.facts(args[0]).expect("checked value").into_owned();
            facts.bits.0 |= verin_kernel::FactBits::PRESENTATION;
            facts
        }),
    })?;
    Ok(())
}

pub fn with_names(ctx: &Ctx<'_>, value: Expr, names: &[Expr]) -> Result<Expr, Error> {
    let head = ctx
        .registry()
        .function(NAMES)
        .ok_or_else(|| invalid("variables", "binder presentation is not registered"))?;
    let mut arguments = vec![value];
    arguments.extend_from_slice(names);
    ctx.construct(head, &arguments)
}

pub fn names<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<Option<(Expr, &'w [Expr])>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: [value, names @ ..],
        } if ctx.registry().function(NAMES) == Some(function) => Some((*value, names)),
        _ => None,
    })
}
