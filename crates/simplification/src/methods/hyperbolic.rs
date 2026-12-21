//! Change coordinates between hyperbolic addition formulas. The checked
//! `trig` method verifies both the result and its domain in Euler coordinates.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FunctionId};

use super::Tools;
use crate::rewrite::{
    argument_of, arguments_of, factor_slice, half, integer, power_parts, product, relation, sign,
    small_integer, sum, terms,
};

/// `(scale, argument, optional reciprocal base)` for a scalar multiple of
/// a wave, optionally divided by another expression.
struct Term {
    scale: Expr,
    angle: Expr,
    divisor: Option<Expr>,
}

fn read(ctx: &Ctx<'_>, e: Expr, head: FunctionId, quotient: bool) -> Result<Option<Term>, Error> {
    let mut angle = None;
    let mut divisor = None;
    let mut scale = Vec::new();
    for (i, &factor) in factor_slice(ctx, &e)?.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        if let Some(u) = argument_of(ctx, factor, head)? {
            if angle.replace(u).is_some() {
                return Ok(None);
            }
        } else if quotient
            && let (base, Some(n)) = power_parts(ctx, factor)?
            && small_integer(ctx, n)? == Some(-1)
            && arguments_of(ctx, base, B::Add.id())?.is_some()
        {
            if divisor.replace(base).is_some() {
                return Ok(None);
            }
        } else {
            scale.push(factor);
        }
    }
    let Some(angle) = angle else { return Ok(None) };
    let scale = product(ctx, &scale)?;
    Ok(ctx.facts(scale)?.is_finite_scalar().then_some(Term {
        scale,
        angle,
        divisor,
    }))
}

/// Split u and v into center and offset without expanding either angle.
/// Collect coefficients of the outer additive terms only.
fn midpoint(ctx: &Ctx<'_>, u: Expr, v: Expr, difference: bool) -> Result<Expr, Error> {
    let h = half(ctx)?;
    let k = if difference {
        ctx.multiply(integer(ctx, -1)?, h)?
    } else {
        h
    };
    let mut parts = Vec::new();
    for (coefficient, angle) in [(h, u), (k, v)] {
        for (i, term) in terms(ctx, angle)?.into_iter().enumerate() {
            super::checkpoint(ctx, i)?;
            parts.push(ctx.multiply(coefficient, term)?);
        }
    }
    sum(ctx, &parts)
}

pub(super) fn products(tools: &Tools<'_, '_>, a: Expr, b: Expr) -> Result<Option<Expr>, Error> {
    let (Some(sinh), Some(cosh)) = (tools.sinh, tools.cosh) else {
        return Ok(None);
    };
    let ctx = tools.ctx;
    for head in [sinh, cosh] {
        let (Some(u), Some(v)) = (read(ctx, a, head, false)?, read(ctx, b, head, false)?) else {
            continue;
        };
        let same_sign = u.scale == v.scale;
        if !same_sign && u.scale != ctx.multiply(integer(ctx, -1)?, v.scale)? {
            continue;
        }
        let f = if (head == sinh) == same_sign {
            sinh
        } else {
            cosh
        };
        let g = if same_sign { cosh } else { sinh };
        return Ok(Some(product(
            ctx,
            &[
                integer(ctx, 2)?,
                u.scale,
                ctx.construct(f, &[midpoint(ctx, u.angle, v.angle, false)?])?,
                ctx.construct(g, &[midpoint(ctx, u.angle, v.angle, true)?])?,
            ],
        )?));
    }
    Ok(None)
}

/// Contract matched cosh/sinh products to the sum or difference angle.
/// Matching the argument pair before combining angles also works off the
/// real axis, without introducing tangent denominators or branch choices.
pub(super) fn addition(tools: &Tools<'_, '_>, a: Expr, b: Expr) -> Result<Option<Expr>, Error> {
    let (Some(cosh), Some(sinh)) = (tools.cosh, tools.sinh) else {
        return Ok(None);
    };
    let ctx = tools.ctx;
    let wave_pair = |e, head| -> Result<Option<_>, Error> {
        let factors = factor_slice(ctx, &e)?;
        let (left, right, scale) = match *factors {
            [scalar, u, v] => (u, v, scalar),
            [u, v] => (u, v, integer(ctx, 1)?),
            _ => return Ok(None),
        };
        let (Some(u), Some(v)) = (
            argument_of(ctx, left, head)?,
            argument_of(ctx, right, head)?,
        ) else {
            return Ok(None);
        };
        if !ctx.facts(scale)?.is_finite_scalar() {
            return Ok(None);
        }
        Ok(Some((u, v, scale)))
    };
    for (a, b) in [(a, b), (b, a)] {
        let (Some((u, v, scale)), Some((x, y, other))) = (wave_pair(a, cosh)?, wave_pair(b, sinh)?)
        else {
            continue;
        };
        if (u != x || v != y) && (u != y || v != x) {
            continue;
        }
        let negative = scale != other;
        let minus = integer(ctx, -1)?;
        if negative && ctx.multiply(minus, other)? != scale {
            continue;
        }
        let angle = if negative {
            let mut parts = terms(ctx, u)?;
            for (i, term) in terms(ctx, v)?.into_iter().enumerate() {
                super::checkpoint(ctx, i)?;
                parts.push(ctx.multiply(minus, term)?);
            }
            sum(ctx, &parts)?
        } else {
            ctx.add(u, v)?
        };
        return Ok(Some(ctx.multiply(scale, ctx.construct(cosh, &[angle])?)?));
    }
    Ok(None)
}

/// Read the shared denominator of the tangent addition formula. The
/// canonical calls may already carry signed angles; a negative product is
/// represented by reversing the sign of the second angle.
fn tangent_divisor(
    ctx: &Ctx<'_>,
    e: Expr,
    tanh: FunctionId,
) -> Result<Option<(Expr, Expr, i64)>, Error> {
    let Some(&[a, b]) = arguments_of(ctx, e, B::Add.id())? else {
        return Ok(None);
    };
    let p = if small_integer(ctx, a)? == Some(1) {
        b
    } else if small_integer(ctx, b)? == Some(1) {
        a
    } else {
        return Ok(None);
    };
    let mut parts = factor_slice(ctx, &p)?;
    let mut negative = false;
    if let [c, tail @ ..] = parts
        && small_integer(ctx, *c)? == Some(-1)
    {
        negative = true;
        parts = tail;
    }
    let &[a, b] = parts else { return Ok(None) };
    let (Some(u), Some(v)) = (argument_of(ctx, a, tanh)?, argument_of(ctx, b, tanh)?) else {
        return Ok(None);
    };
    if u == v {
        return Ok(None);
    }
    Ok(Some((u, v, if negative { -1 } else { 1 })))
}

/// Collect a pair over the addition denominator, then change between the
/// two product modes A and B and their sum sinh(u+v). Each term contributes
/// a coefficient vector: (1,1) for tanh(u+v), (1,0) or (0,1) for a quotient
/// with numerator tanh(u) or tanh(v), respectively (up to sign and scale).
/// This admits arbitrary scales and either direction of the addition
/// formula without selecting a special residual shape.
pub(super) fn tangent(tools: &mut Tools<'_, '_>, a: Expr, b: Expr) -> Result<Option<Expr>, Error> {
    let ctx = tools.ctx;
    let (Some(sinh), Some(cosh), Some(tanh)) = (tools.sinh, tools.cosh, tools.tanh) else {
        return Ok(None);
    };
    let (Some(a), Some(b)) = (read(ctx, a, tanh, true)?, read(ctx, b, tanh, true)?) else {
        return Ok(None);
    };
    let Some(divisor) = a.divisor.or(b.divisor) else {
        return Ok(None);
    };
    let Some((u, v, orientation)) = tangent_divisor(ctx, divisor, tanh)? else {
        return Ok(None);
    };
    let v_signed = ctx.multiply(integer(ctx, orientation)?, v)?;
    let center = ctx.add(u, v_signed)?;
    let zero = integer(ctx, 0)?;
    let minus = integer(ctx, -1)?;
    let coordinates = |term: Term| -> Result<Option<(Expr, Expr)>, Error> {
        Ok(match term.divisor {
            None if term.angle == center => Some((term.scale, term.scale)),
            Some(d) if d == divisor && term.angle == u => Some((term.scale, zero)),
            Some(d) if d == divisor && term.angle == v => {
                Some((zero, ctx.multiply(integer(ctx, orientation)?, term.scale)?))
            }
            _ => None,
        })
    };
    let (Some((p, q)), Some((r, s))) = (coordinates(a)?, coordinates(b)?) else {
        return Ok(None);
    };
    let p = ctx.add(p, r)?;
    let q = ctx.add(q, s)?;
    let cu = ctx.construct(cosh, &[u])?;
    let cv = ctx.construct(cosh, &[v])?;
    let c = ctx.construct(cosh, &[center])?;
    let su = ctx.construct(sinh, &[u])?;
    let sv = ctx.construct(sinh, &[v_signed])?;
    let mut guards = Vec::new();
    // Both constituent cosines are required by the source quotient. The
    // resulting sum angle is also required even after a total cancellation.
    for pole in [cu, cv, c] {
        if !sign(ctx, pole)?.nonzero {
            guards.push(relation(ctx, B::NotEqual, pole, zero)?);
        }
    }
    let inverse = ctx.power(c, minus)?;
    let angle_tanh = ctx.construct(tanh, &[center])?;
    let mut best = None;
    // Use A,B alone or combine either complete coefficient with A+B.
    for common in [zero, p, q] {
        let negative = ctx.multiply(minus, common)?;
        let left = ctx.add(p, negative)?;
        let right = ctx.add(q, negative)?;
        let mut parts = Vec::with_capacity(3);
        if common != zero {
            parts.push(ctx.multiply(common, angle_tanh)?);
        }
        if left != zero {
            parts.push(product(ctx, &[left, su, cv, inverse])?);
        }
        if right != zero {
            parts.push(product(ctx, &[right, cu, sv, inverse])?);
        }
        let output = sum(ctx, &parts)?;
        let output = ctx.guarded(output, &guards)?;
        let size = tools.size(output)?;
        if best.is_none_or(|(prior, _)| size < prior) {
            best = Some((size, output));
        }
    }
    Ok(best.map(|(_, e)| e))
}
