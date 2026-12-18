//! Abstract and instantiate discrete indices using lexical slots. The
//! domain argument of a nested sum is *outside* its own binder.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, IdMap, NodeView};

pub(super) fn abstract_body(ctx: &Ctx<'_>, body: Expr, variables: &[Expr]) -> Result<Expr, Error> {
    let arity = u32::try_from(variables.len())
        .map_err(|_| crate::invalid("variables", "too many indices"))?;
    let body = walk(
        ctx,
        body,
        Mode::Abstract(variables),
        0,
        &mut IdMap::default(),
    )?;
    ctx.lambda(arity, body)
}

pub(super) fn instantiate(ctx: &Ctx<'_>, lambda: Expr, values: &[Expr]) -> Result<Expr, Error> {
    let NodeView::Lambda { arity, body } = ctx.view(lambda)? else {
        return Err(crate::invalid(
            "variables",
            "expected a bound summand or factor",
        ));
    };
    if arity as usize != values.len() {
        return Err(crate::invalid(
            "over",
            "each point must give one value per index",
        ));
    }
    walk(
        ctx,
        body,
        Mode::Instantiate(values),
        0,
        &mut IdMap::default(),
    )
}

#[derive(Clone, Copy)]
enum Mode<'a> {
    Abstract(&'a [Expr]),
    Instantiate(&'a [Expr]),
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
            .ok_or_else(|| crate::invalid("variables", "too many nested indices"))
    };
    let result = if let Mode::Abstract(variables) = mode
        && matches!(ctx.view(e)?, NodeView::Symbol(_))
        && let Some(i) = variables.iter().position(|&v| v == e)
    {
        ctx.slot(plus(depth, i as u32)?)?
    } else {
        match ctx.view(e)? {
            NodeView::Slot(i) if i >= depth => match mode {
                Mode::Abstract(v) => ctx.slot(plus(i, v.len() as u32)?)?,
                Mode::Lift(amount) => ctx.slot(plus(i, amount)?)?,
                Mode::Instantiate(values) => match values.get((i - depth) as usize) {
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
                    ctx.apply(new_head, &args)?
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
