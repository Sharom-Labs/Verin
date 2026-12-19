//! Quadratic surds. Only closed, exact integral coefficients are read;
//! selection never guesses a sign or substitutes the other square-root branch.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, FunctionId, Integer, NodeView, Rational,
};

use super::Tools;
use crate::rewrite::{Rewrite, arguments_of, integer, small_integer};

pub(super) fn applies(tools: &Tools<'_, '_>, _: FunctionId, args: &[Expr]) -> Result<bool, Error> {
    let [_, exponent] = args else {
        return Ok(false);
    };
    Ok(matches!(tools.ctx.view(*exponent)?, NodeView::Rational(q)
        if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2)))
}

/// `sqrt(a + b sqrt(c))` with positive `a,c`, and an exact square
/// discriminant `d² = a² − b²c`. The two radicands `(a ± d)/2` are
/// nonnegative; when `b < 0` subtract the *smaller* root.
pub(super) fn denest(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    _root: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let Some(&[base, exponent]) = arguments_of(ctx, node, B::Power.id())? else {
        return Ok(None);
    };
    let Some((a, b, c)) = surd(ctx, base)? else {
        return Ok(None);
    };
    if a <= 0 {
        return Ok(None);
    }
    let a = i128::from(a);
    let b2c = i128::from(b).pow(2).checked_mul(i128::from(c));
    let Some(delta) = b2c.and_then(|v| u128::try_from(a * a - v).ok()) else {
        return Ok(None);
    };
    let d = delta.isqrt();
    if d * d != delta {
        return Ok(None);
    }
    let (Ok(u), Ok(v)) = (i64::try_from(a + d as i128), i64::try_from(a - d as i128)) else {
        return Ok(None);
    };
    let root = |z| ctx.power(ctx.multiply(integer(ctx, z)?, exponent)?, exponent);
    let (u, v) = (root(u)?, root(v)?);
    let output = ctx.add(
        u,
        if b < 0 {
            ctx.multiply(integer(ctx, -1)?, v)?
        } else {
            v
        },
    )?;
    tools.best(
        node,
        vec![Rewrite::new(
            output,
            &["Verin.Rules.simplifyRadicalPositiveSquare"],
        )],
    )
}

pub(super) fn reciprocal(
    tools: &Tools<'_, '_>,
    _: FunctionId,
    args: &[Expr],
) -> Result<bool, Error> {
    let [_, exponent] = args else {
        return Ok(false);
    };
    Ok(small_integer(tools.ctx, *exponent)? == Some(-1))
}

/// Divide by the nonzero rational norm of a closed quadratic surd.
pub(super) fn rationalize(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    _root: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let Some(&[base, _]) = arguments_of(ctx, node, B::Power.id())? else {
        return Ok(None);
    };
    let Some((a, b, c)) = surd(ctx, base)? else {
        return Ok(None);
    };
    let a = i128::from(a);
    let b = i128::from(b);
    let Some(norm) = b
        .pow(2)
        .checked_mul(i128::from(c))
        .map(|v| a * a - v)
        .filter(|&n| n != 0)
    else {
        return Ok(None);
    };
    let fraction = |n| {
        ctx.rational(Rational::new(
            Integer::from_i128(n),
            Integer::from_i128(norm),
            ctx.run(),
        )?)
    };
    let radical = ctx.power(integer(ctx, c)?, crate::rewrite::half(ctx)?)?;
    let output = ctx.add(fraction(a)?, ctx.multiply(fraction(-b)?, radical)?)?;
    tools.best(
        node,
        vec![Rewrite::new(
            output,
            &["Verin.Rules.simplifyRadicalInverse"],
        )],
    )
}

/// Read the canonical sum's rational part and signed radical.
fn surd(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(i64, i64, i64)>, Error> {
    let Some(&[left, right]) = arguments_of(ctx, e, B::Add.id())? else {
        return Ok(None);
    };
    let (a, radical) = if let Some(a) = small_integer(ctx, left)? {
        (a, right)
    } else if let Some(a) = small_integer(ctx, right)? {
        (a, left)
    } else {
        return Ok(None);
    };
    let (b, root) = if let Some(&[factor, root]) = arguments_of(ctx, radical, B::Multiply.id())? {
        let Some(b) = small_integer(ctx, factor)? else {
            return Ok(None);
        };
        (b, root)
    } else {
        (1, radical)
    };
    let Some(&[c, half]) = arguments_of(ctx, root, B::Power.id())? else {
        return Ok(None);
    };
    if !matches!(ctx.view(half)?, NodeView::Rational(q)
        if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))
    {
        return Ok(None);
    }
    Ok(small_integer(ctx, c)?.filter(|&c| c > 0).map(|c| (a, b, c)))
}
