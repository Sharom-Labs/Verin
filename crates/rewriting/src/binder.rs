//! Abstract and instantiate discrete indices using lexical slots. The
//! domain argument of a nested sum is *outside* its own binder.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, IdMap, NodeView};

/// Abstracts the given symbols into a canonical lexical lambda.
pub fn abstract_body(ctx: &Ctx<'_>, body: Expr, variables: &[Expr]) -> Result<Expr, Error> {
    let arity =
        u32::try_from(variables.len()).map_err(|_| invalid("variables", "too many indices"))?;
    let body = walk(
        ctx,
        body,
        Mode::Abstract(variables),
        0,
        &mut IdMap::default(),
    )?;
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

/// Specializes a lexical lambda, lifting free slots to avoid capture.
pub fn instantiate(ctx: &Ctx<'_>, lambda: Expr, values: &[Expr]) -> Result<Expr, Error> {
    instantiate_at(ctx, lambda, values, 0)
}

fn instantiate_at(ctx: &Ctx<'_>, lambda: Expr, values: &[Expr], calls: u32) -> Result<Expr, Error> {
    let NodeView::Lambda { arity, body } = ctx.view(lambda)? else {
        return Err(invalid("variables", "expected a bound summand or factor"));
    };
    if arity as usize != values.len() {
        return Err(invalid("over", "each point must give one value per index"));
    }
    walk(
        ctx,
        body,
        Mode::Instantiate(values, calls),
        0,
        &mut IdMap::default(),
    )
}

/// Apply a lexical head using the same capture-avoiding substitution as
/// scoped folds. Keep guards on the application, even for unused arguments.
pub fn apply(ctx: &Ctx<'_>, head: Expr, arguments: &[Expr]) -> Result<Expr, Error> {
    apply_at(ctx, head, arguments, 0)
}

fn apply_at(ctx: &Ctx<'_>, head: Expr, arguments: &[Expr], calls: u32) -> Result<Expr, Error> {
    let (plain, mut guards) = match ctx.view(head)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (head, Vec::new()),
    };
    if !matches!(ctx.view(plain)?, NodeView::Lambda { arity, .. } if arity as usize == arguments.len())
    {
        return ctx.apply(head, arguments);
    }
    // An untyped lambda may call itself forever. Bound the nested reductions
    // even when no wall-clock budget was supplied.
    if calls >= 64 {
        return Err(invalid("arguments", "too many nested lexical calls"));
    }
    let args = arguments
        .iter()
        .map(|&argument| match ctx.view(argument)? {
            NodeView::Guarded { value, conditions } => {
                guards.extend_from_slice(conditions);
                Ok(value)
            }
            _ => Ok(argument),
        })
        .collect::<Result<Vec<_>, Error>>()?;
    let result = instantiate_at(ctx, plain, &args, calls + 1)?;
    ctx.guarded(result, &guards)
}

#[derive(Clone, Copy)]
enum Mode<'a> {
    Abstract(&'a [Expr]),
    Instantiate(&'a [Expr], u32),
    // Insert an expression at greater lexical depth without changing its free slots.
    Lift(u32),
}

fn walk(
    ctx: &Ctx<'_>,
    e: Expr,
    mode: Mode<'_>,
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
    let result = if let Mode::Abstract(variables) = mode
        && matches!(ctx.view(e)?, NodeView::Symbol(_))
        && let Some(i) = variables.iter().position(|&v| v == e)
    {
        ctx.slot(plus(depth, i as u32)?)?
    } else if let Some((value, names)) = names(ctx, e)? {
        let replacement = walk(ctx, value, mode, depth, memo)?;
        if matches!(mode, Mode::Abstract(_)) {
            replacement
        } else if value == replacement {
            e
        } else {
            with_names(ctx, replacement, names)?
        }
    } else {
        match ctx.view(e)? {
            NodeView::Slot(i) if i >= depth => match mode {
                Mode::Abstract(v) => ctx.slot(plus(i, v.len() as u32)?)?,
                Mode::Lift(amount) => ctx.slot(plus(i, amount)?)?,
                Mode::Instantiate(values, _) => match values.get((i - depth) as usize) {
                    Some(&v) if depth == 0 => v,
                    Some(&v) => walk(ctx, v, Mode::Lift(depth), 0, &mut IdMap::default())?,
                    None => ctx.slot(i - values.len() as u32)?,
                },
            },
            NodeView::Lambda { arity, body } => {
                let updated = walk(ctx, body, mode, plus(depth, arity)?, memo)?;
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
                if matches!(function, f if f == B::ForAll.id() || f == B::Exists.id())
                    && let Mode::Abstract(variables) = mode
                    && let Some((&body, bound)) = arguments.split_last()
                {
                    // Keep the slot numbering of the other indices. A named
                    // quantifier masks the same symbol only in its own body.
                    let hidden = variables
                        .iter()
                        .map(|&v| if bound.contains(&v) { e } else { v })
                        .collect::<Vec<_>>();
                    altered.extend_from_slice(bound);
                    altered.push(walk(
                        ctx,
                        body,
                        Mode::Abstract(&hidden),
                        depth,
                        &mut IdMap::default(),
                    )?);
                } else {
                    for &part in arguments {
                        altered.push(walk(ctx, part, mode, depth, memo)?);
                    }
                }
                if altered == arguments {
                    e
                } else {
                    ctx.construct(function, &altered)?
                }
            }
            NodeView::Apply { head, arguments } => {
                let new_head = walk(ctx, head, mode, depth, memo)?;
                let args = arguments
                    .iter()
                    .map(|&p| walk(ctx, p, mode, depth, memo))
                    .collect::<Result<Vec<_>, _>>()?;
                if new_head == head && args == arguments {
                    e
                } else {
                    let calls = match mode {
                        Mode::Instantiate(_, calls) => calls,
                        _ => 0,
                    };
                    apply_at(ctx, new_head, &args, calls)?
                }
            }
            NodeView::Guarded { value, conditions } => {
                let out = walk(ctx, value, mode, depth, memo)?;
                let guards = conditions
                    .iter()
                    .map(|&p| walk(ctx, p, mode, depth, memo))
                    .collect::<Result<Vec<_>, _>>()?;
                if out == value && guards == conditions {
                    e
                } else {
                    ctx.guarded(out, &guards)?
                }
            }
            NodeView::Pending(_) => walk(ctx, ctx.force(e)?, mode, depth, memo)?,
            // Operators are closed function values; their formula's slots
            // belong to the operator and are not summation indices.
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

pub(crate) const NAMES: &str = "binder_names";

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
