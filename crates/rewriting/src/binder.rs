//! Abstract and instantiate discrete indices using lexical slots. The
//! domain argument of a nested sum is *outside* its own binder.

use verin_kernel::{BINDER_NAMES, Ctx, Error, ErrorKind, Expr, IdMap, NodeView, bound_symbols};

/// Abstracts the given symbols into a canonical lexical lambda.
pub fn abstract_body(ctx: &Ctx<'_>, body: Expr, variables: &[Expr]) -> Result<Expr, Error> {
    let arity =
        u32::try_from(variables.len()).map_err(|_| invalid("variables", "too many indices"))?;
    let body = walk(ctx, body, variables, 0, &mut IdMap::default())?;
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
/// a value a quantifier would capture, as every application does.
pub fn instantiate(ctx: &Ctx<'_>, lambda: Expr, values: &[Expr]) -> Result<Expr, Error> {
    let NodeView::Lambda { arity, body } = ctx.view(lambda)? else {
        return Err(invalid("variables", "expected a bound summand or factor"));
    };
    if arity as usize != values.len() {
        return Err(invalid("over", "each point must give one value per index"));
    }
    ctx.instantiate_body(body, values)
}

/// Replaces `variables` by the slots of a lambda put around `e`, which lies
/// `depth` slots inside it, and moves the free slots of `e` past them.
fn walk(
    ctx: &Ctx<'_>,
    e: Expr,
    variables: &[Expr],
    depth: u32,
    memo: &mut IdMap<(Expr, u32), Expr>,
) -> Result<Expr, Error> {
    if let Some(&done) = memo.get(&(e, depth)) {
        return Ok(done);
    }
    if memo.len().is_multiple_of(256) {
        ctx.check()?;
    }
    let plus = |a: u32, b: u32| {
        a.checked_add(b)
            .ok_or_else(|| invalid("variables", "too many nested indices"))
    };
    let result = if matches!(ctx.view(e)?, NodeView::Symbol(_))
        && let Some(i) = variables.iter().position(|&v| v == e)
    {
        ctx.slot(plus(depth, i as u32)?)?
    } else if let Some((value, _)) = names(ctx, e)? {
        walk(ctx, value, variables, depth, memo)?
    } else {
        match ctx.view(e)? {
            NodeView::Slot(i) if i >= depth => ctx.slot(plus(i, variables.len() as u32)?)?,
            NodeView::Lambda { arity, body } => {
                let updated = walk(ctx, body, variables, plus(depth, arity)?, memo)?;
                if body == updated {
                    e
                } else {
                    ctx.lambda(arity, updated)?
                }
            }
            NodeView::Call {
                function,
                arguments,
            } => {
                let mut altered = Vec::with_capacity(arguments.len());
                if let Some((body, bound)) = bound_symbols(function, arguments) {
                    // Keep the slot numbering of the other indices. A named
                    // quantifier masks the same symbol only in its own body.
                    let hidden = variables
                        .iter()
                        .map(|&v| if bound.contains(&v) { e } else { v })
                        .collect::<Vec<_>>();
                    altered.extend_from_slice(bound);
                    altered.push(walk(ctx, body, &hidden, depth, &mut IdMap::default())?);
                } else {
                    for &part in arguments {
                        altered.push(walk(ctx, part, variables, depth, memo)?);
                    }
                }
                if altered == arguments {
                    e
                } else {
                    ctx.construct(function, &altered)?
                }
            }
            NodeView::Apply { head, arguments } => {
                let new_head = walk(ctx, head, variables, depth, memo)?;
                let args = arguments
                    .iter()
                    .map(|&p| walk(ctx, p, variables, depth, memo))
                    .collect::<Result<Vec<_>, _>>()?;
                if new_head == head && args == arguments {
                    e
                } else {
                    ctx.apply(new_head, &args)?
                }
            }
            NodeView::Guarded { value, conditions } => {
                let out = walk(ctx, value, variables, depth, memo)?;
                let guards = conditions
                    .iter()
                    .map(|&p| walk(ctx, p, variables, depth, memo))
                    .collect::<Result<Vec<_>, _>>()?;
                if out == value && guards == conditions {
                    e
                } else {
                    ctx.guarded(out, &guards)?
                }
            }
            NodeView::Pending(_) => walk(ctx, ctx.force(e)?, variables, depth, memo)?,
            // An anonymous operator is its formula. A named one is closed.
            NodeView::Operator {
                name: None,
                formula,
            } => {
                let updated = walk(ctx, formula, variables, depth, memo)?;
                if updated == formula {
                    e
                } else {
                    ctx.restore_operator(None, updated)?
                }
            }
            _ => e,
        }
    };
    memo.insert((e, depth), result);
    Ok(result)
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
