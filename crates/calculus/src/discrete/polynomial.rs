//! Newton's forward-difference basis gives the Faulhaber polynomial without
//! a table of powers. If p(k) = Σ Δ^j p(0) binom(k,j), then replacing each
//! binomial by binom(k,j+1) gives an exact forward antidifference.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, IdMap, Integer, NodeView};

use super::{binder, div, int, sub};

pub(super) const MAX_DEGREE: u32 = 32;

pub(super) fn degree(
    ctx: &Ctx<'_>,
    e: Expr,
    memo: &mut IdMap<Expr, Option<u32>>,
) -> Result<Option<u32>, Error> {
    if let Some(&d) = memo.get(&e) {
        return Ok(d);
    }
    ctx.check()?;
    let result = (|| -> Result<Option<u32>, Error> {
        Ok(Some(match ctx.view(e)? {
            NodeView::Slot(0) => 1,
            NodeView::Integer(_) | NodeView::Rational(_) => 0,
            NodeView::Symbol(_)
                if ctx.facts(e)?.is_finite_scalar() && ctx.facts(e)?.slots.is_empty() =>
            {
                0
            }
            NodeView::Call {
                function,
                arguments: [base, exponent],
            } if function == B::Power.id() => {
                let NodeView::Integer(p) = ctx.view(*exponent)? else {
                    return Ok(None);
                };
                let Some(p) = p.to_i64().and_then(|p| u32::try_from(p).ok()) else {
                    return Ok(None);
                };
                let Some(d) = degree(ctx, *base, memo)?.and_then(|d| d.checked_mul(p)) else {
                    return Ok(None);
                };
                d
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() || function == B::Multiply.id() => {
                let mut d: u32 = 0;
                for &part in arguments {
                    let Some(i) = degree(ctx, part, memo)? else {
                        return Ok(None);
                    };
                    d = if function == B::Add.id() {
                        d.max(i)
                    } else {
                        d + i
                    };
                    if d > MAX_DEGREE {
                        return Ok(None);
                    }
                }
                d
            }
            _ => return Ok(None),
        })
        .filter(|&d| d <= MAX_DEGREE))
    })()?;
    memo.insert(e, result);
    Ok(result)
}

pub(super) fn sum(ctx: &Ctx<'_>, lambda: Expr, a: Expr, b: Expr) -> Result<Option<Expr>, Error> {
    let NodeView::Lambda { arity: 1, body } = ctx.view(lambda)? else {
        return Ok(None);
    };
    let Some(d) = degree(ctx, body, &mut IdMap::default())? else {
        return Ok(None);
    };
    let mut samples = (0..=d)
        .map(|n| binder::instantiate(ctx, lambda, &[int(ctx, i64::from(n))?]))
        .collect::<Result<Vec<_>, _>>()?;
    let one = int(ctx, 1)?;
    let mut a_term = one;
    let mut b_term = one;
    let upper = ctx.add(b, one)?;
    let mut answer = ctx.integer(Integer::ZERO)?;
    for order in 0..=d {
        ctx.check()?;
        let denom = int(ctx, i64::from(order) + 1)?;
        let i = int(ctx, i64::from(order))?;
        a_term = div(ctx, ctx.multiply(a_term, sub(ctx, a, i)?)?, denom)?;
        b_term = div(ctx, ctx.multiply(b_term, sub(ctx, upper, i)?)?, denom)?;
        answer = ctx.add(answer, ctx.multiply(samples[0], sub(ctx, b_term, a_term)?)?)?;
        for j in 0..samples.len() - 1 {
            samples[j] = sub(ctx, samples[j + 1], samples[j])?;
        }
        samples.pop();
    }
    Ok(Some(answer))
}
