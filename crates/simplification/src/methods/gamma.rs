//! Contractions of Gamma products and quotients. Positive real arguments
//! avoid all poles of Gamma and keep the reflection denominator nonzero.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FunctionId, NodeView};

use super::Tools;
use crate::rewrite::{
    Rewrite, argument_of, arguments_of, half, integer, product, sign, small_integer,
};

pub(super) fn applies(tools: &Tools<'_, '_>, _: FunctionId, args: &[Expr]) -> Result<bool, Error> {
    let Some(gamma) = tools.special.gamma else {
        return Ok(false);
    };
    if !matches!(args.len(), 2 | 3) {
        return Ok(false);
    }
    for &arg in args {
        if matches!(tools.ctx.view(arg)?, NodeView::Call { function, .. } if function == gamma) {
            return Ok(true);
        }
    }
    Ok(false)
}

pub(super) fn recurrence(
    tools: &mut Tools<'_, '_>,
    e: Expr,
    _: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let Some(gamma) = tools.special.gamma else {
        return Ok(None);
    };
    let Some(&[a, b]) = arguments_of(ctx, e, B::Multiply.id())? else {
        return Ok(None);
    };
    for (u, v) in [(a, b), (b, a)] {
        let Some(z) = argument_of(ctx, u, gamma)? else {
            continue;
        };
        let Some(&[base, exponent]) = arguments_of(ctx, v, B::Power.id())? else {
            continue;
        };
        if small_integer(ctx, exponent)? != Some(-1) {
            continue;
        }
        let Some(x) = argument_of(ctx, base, gamma)? else {
            continue;
        };
        if positive(ctx, x)? && ctx.add(x, integer(ctx, 1)?)? == z {
            return proposal(tools, e, x, "Verin.Rules.simplifyGammaRatio");
        }
    }
    Ok(None)
}

pub(super) fn reflection(
    tools: &mut Tools<'_, '_>,
    e: Expr,
    _: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let Some(gamma) = tools.special.gamma else {
        return Ok(None);
    };
    let Some(&[a, b]) = arguments_of(ctx, e, B::Multiply.id())? else {
        return Ok(None);
    };
    let (Some(x), Some(y)) = (argument_of(ctx, a, gamma)?, argument_of(ctx, b, gamma)?) else {
        return Ok(None);
    };
    let one = integer(ctx, 1)?;
    if !positive(ctx, x)? || !positive(ctx, y)? || ctx.add(x, y)? != one {
        return Ok(None);
    }
    let Some(pi) = pi(ctx)? else { return Ok(None) };
    let wave = ctx.construct_builtin(B::Sin, &[ctx.multiply(pi, x)?])?;
    let out = ctx.multiply(pi, ctx.power(wave, integer(ctx, -1)?)?)?;
    proposal(tools, e, out, "Verin.Rules.simplifyGammaReflection")
}

pub(super) fn duplication(
    tools: &mut Tools<'_, '_>,
    e: Expr,
    _: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let Some(gamma) = tools.special.gamma else {
        return Ok(None);
    };
    let Some(&[a, b, c]) = arguments_of(ctx, e, B::Multiply.id())? else {
        return Ok(None);
    };
    let Some(pi) = pi(ctx)? else { return Ok(None) };
    let root_pi = ctx.power(pi, half(ctx)?)?;
    for (value, scale, root) in [
        (a, b, c),
        (a, c, b),
        (b, a, c),
        (b, c, a),
        (c, a, b),
        (c, b, a),
    ] {
        if root != root_pi {
            continue;
        }
        let Some(t) = argument_of(ctx, value, gamma)? else {
            continue;
        };
        let Some(&[two, exponent]) = arguments_of(ctx, scale, B::Power.id())? else {
            continue;
        };
        if small_integer(ctx, two)? != Some(2)
            || exponent != ctx.add(integer(ctx, 1)?, ctx.multiply(integer(ctx, -1)?, t)?)?
        {
            continue;
        }
        let x = ctx.multiply(half(ctx)?, t)?;
        if !positive(ctx, x)? {
            continue;
        }
        let y = ctx.add(x, half(ctx)?)?;
        let out = product(
            ctx,
            &[ctx.construct(gamma, &[x])?, ctx.construct(gamma, &[y])?],
        )?;
        return proposal(tools, e, out, "Verin.Rules.simplifyGammaDuplication");
    }
    Ok(None)
}

fn positive(ctx: &Ctx<'_>, x: Expr) -> Result<bool, Error> {
    let sign = sign(ctx, x)?;
    Ok(sign.real && sign.positive && ctx.facts(x)?.is_finite_scalar())
}

fn pi(ctx: &Ctx<'_>) -> Result<Option<Expr>, Error> {
    ctx.registry()
        .function("pi")
        .map(|id| ctx.construct(id, &[]))
        .transpose()
}

fn proposal(
    tools: &mut Tools<'_, '_>,
    e: Expr,
    out: Expr,
    theorem: &'static str,
) -> Result<Option<Rewrite>, Error> {
    tools.best(e, vec![Rewrite::new(out, &[theorem])])
}
