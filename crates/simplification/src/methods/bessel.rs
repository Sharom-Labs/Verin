//! Contractions of Bessel J at literal integer order. Those orders have
//! no argument cut, but the recurrence divided by x needs x ≠ 0.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FunctionId};

use super::Tools;
use crate::rewrite::{Rewrite, arguments_of, integer, sign, small_integer};

pub(super) fn simplify(
    tools: &mut Tools<'_, '_>,
    e: Expr,
    _: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let Some(id) = tools.special.bessel else {
        return Ok(None);
    };
    if let Some((n, x)) = parts(ctx, e, id)? {
        if !ctx.facts(x)?.is_finite_scalar() {
            return Ok(None);
        }
        if let Some(m) = n.checked_neg().filter(|_| n < 0) {
            let out = build(ctx, id, m, x)?;
            return proposal(
                tools,
                e,
                signed(ctx, out, n)?,
                "Verin.Rules.besselJNegativeOrder",
            );
        }
        if let Some(y) = unsigned_argument(ctx, x)? {
            let out = build(ctx, id, n, y)?;
            return proposal(
                tools,
                e,
                signed(ctx, out, n)?,
                "Verin.Rules.besselJNegativeArgument",
            );
        }
        return Ok(None);
    }
    let Some(&[a, b]) = arguments_of(ctx, e, B::Add.id())? else {
        return Ok(None);
    };
    let direct = (parts(ctx, a, id)?, parts(ctx, b, id)?);
    let (lo, hi, x, divided) = if let (Some((i, x)), Some((j, y))) = direct {
        if x != y || !sign(ctx, x)?.nonzero {
            return Ok(None);
        }
        (i.min(j), i.max(j), x, true)
    } else if let (Some((i, x)), Some((j, y))) = (scaled(ctx, a, id)?, scaled(ctx, b, id)?) {
        if x != y {
            return Ok(None);
        }
        (i.min(j), i.max(j), x, false)
    } else {
        return Ok(None);
    };
    if lo < 0 || lo.checked_add(2) != Some(hi) || !ctx.facts(x)?.is_finite_scalar() {
        return Ok(None);
    }
    let n = lo + 1;
    let Some(coefficient) = n.checked_mul(2) else {
        return Ok(None);
    };
    let numerator = ctx.multiply(integer(ctx, coefficient)?, build(ctx, id, n, x)?)?;
    if divided {
        let out = ctx.multiply(numerator, ctx.power(x, integer(ctx, -1)?)?)?;
        proposal(tools, e, out, "Verin.Rules.besselJAdjacentOrders")
    } else {
        proposal(tools, e, numerator, "Verin.Rules.besselJScaledOrders")
    }
}

fn scaled(ctx: &Ctx<'_>, e: Expr, id: FunctionId) -> Result<Option<(i64, Expr)>, Error> {
    let Some(&[a, b]) = arguments_of(ctx, e, B::Multiply.id())? else {
        return Ok(None);
    };
    for (value, scale) in [(a, b), (b, a)] {
        if let Some((n, x)) = parts(ctx, value, id)?
            && x == scale
        {
            return Ok(Some((n, x)));
        }
    }
    Ok(None)
}

fn parts(ctx: &Ctx<'_>, e: Expr, id: FunctionId) -> Result<Option<(i64, Expr)>, Error> {
    Ok(match arguments_of(ctx, e, id)? {
        Some(&[order, x]) => small_integer(ctx, order)?.map(|n| (n, x)),
        _ => None,
    })
}

fn build(ctx: &Ctx<'_>, id: FunctionId, n: i64, x: Expr) -> Result<Expr, Error> {
    ctx.construct(id, &[integer(ctx, n)?, x])
}

fn signed(ctx: &Ctx<'_>, e: Expr, n: i64) -> Result<Expr, Error> {
    if n % 2 == 0 {
        Ok(e)
    } else {
        ctx.multiply(integer(ctx, -1)?, e)
    }
}

fn unsigned_argument(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Expr>, Error> {
    let Some(&[a, b]) = arguments_of(ctx, e, B::Multiply.id())? else {
        return Ok(None);
    };
    Ok(if small_integer(ctx, a)? == Some(-1) {
        Some(b)
    } else if small_integer(ctx, b)? == Some(-1) {
        Some(a)
    } else {
        None
    })
}

fn proposal(
    tools: &mut Tools<'_, '_>,
    e: Expr,
    out: Expr,
    theorem: &'static str,
) -> Result<Option<Rewrite>, Error> {
    tools.best(e, vec![Rewrite::new(out, &[theorem])])
}
