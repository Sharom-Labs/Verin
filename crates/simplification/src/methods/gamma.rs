//! Contractions of Gamma products and quotients with their pole restrictions.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FunctionId, NodeView, StandardDomain};

use super::Tools;
use crate::rewrite::{
    Rewrite, argument_of, arguments_of, half, integer, product, relation, sign, small_integer,
};

fn gamma_argument(tools: &Tools<'_, '_>, e: Expr) -> Result<Option<(FunctionId, Expr)>, Error> {
    let NodeView::Call {
        function,
        arguments: &[argument],
    } = tools.ctx.view(e)?
    else {
        return Ok(None);
    };
    Ok(
        (Some(function) == tools.special.gamma || Some(function) == tools.special.gamma_function)
            .then_some((function, argument)),
    )
}

pub(super) fn applies(tools: &Tools<'_, '_>, _: FunctionId, args: &[Expr]) -> Result<bool, Error> {
    if !matches!(args.len(), 2 | 3) {
        return Ok(false);
    }
    for &arg in args {
        if gamma_argument(tools, arg)?.is_some() {
            return Ok(true);
        }
    }
    Ok(false)
}

pub(super) fn recurrence_applies(
    tools: &Tools<'_, '_>,
    head: FunctionId,
    args: &[Expr],
) -> Result<bool, Error> {
    if let (Some(factorial), [a, b]) = (tools.special.factorial, args)
        && (argument_of(tools.ctx, *a, factorial)?.is_some()
            || argument_of(tools.ctx, *b, factorial)?.is_some())
    {
        return Ok(true);
    }
    applies(tools, head, args)
}

pub(super) fn recurrence(
    tools: &mut Tools<'_, '_>,
    e: Expr,
    _: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let Some(&[a, b]) = arguments_of(ctx, e, B::Multiply.id())? else {
        return Ok(None);
    };
    let factorial = tools.special.factorial;
    for (u, v) in [(a, b), (b, a)] {
        let Some(&[base, exponent]) = arguments_of(ctx, v, B::Power.id())? else {
            continue;
        };
        if small_integer(ctx, exponent)? != Some(-1) {
            continue;
        }
        if let Some(factorial) = factorial
            && let Some(n) = argument_of(ctx, u, factorial)?
            && natural(ctx, n)?
        {
            if base == n {
                let Some(gamma) = ctx.registry().function("gamma") else {
                    continue;
                };
                let value = ctx.construct(gamma, &[n])?;
                return proposal(tools, e, value, "Verin.Rules.simplifyFactorialOverArgument");
            }
            if gamma_argument(tools, base)?.is_some_and(|(_, x)| x == n) {
                let output = if sign(ctx, n)?.nonzero {
                    n
                } else {
                    ctx.guarded(n, &[relation(ctx, B::NotEqual, n, integer(ctx, 0)?)?])?
                };
                return proposal(tools, e, output, "Verin.Rules.simplifyFactorialOverGamma");
            }
        }
        let Some((_, z)) = gamma_argument(tools, u)? else {
            continue;
        };
        let Some((_, x)) = gamma_argument(tools, base)? else {
            continue;
        };
        if !ctx.facts(x)?.is_finite_scalar() || ctx.add(x, integer(ctx, 1)?)? != z {
            continue;
        }
        if positive(ctx, x)? {
            return proposal(tools, e, x, "Verin.Rules.simplifyGammaRatio");
        }
        // A pole of Γ(x+1) is already a pole of Γ(x). The latter is
        // nonzero everywhere it is defined, so this is the whole domain.
        let Some(naturals) = ctx.registry().function("Naturals") else {
            return Ok(None);
        };
        let negative = ctx.multiply(integer(ctx, -1)?, x)?;
        let member =
            ctx.construct_builtin(B::Element, &[negative, ctx.construct(naturals, &[])?])?;
        let domain = ctx.construct_builtin(B::Not, &[member])?;
        let output = ctx.guarded(x, &[domain])?;
        return tools.best(
            e,
            vec![Rewrite::new(
                output,
                &["Verin.Rules.simplifyGammaRatioOffPoles"],
            )],
        );
    }
    Ok(None)
}

pub(super) fn reflection(
    tools: &mut Tools<'_, '_>,
    e: Expr,
    _: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let Some(&[a, b]) = arguments_of(ctx, e, B::Multiply.id())? else {
        return Ok(None);
    };
    let (Some((_, x)), Some((_, y))) = (gamma_argument(tools, a)?, gamma_argument(tools, b)?)
    else {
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
        let Some((gamma, t)) = gamma_argument(tools, value)? else {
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

fn natural(ctx: &Ctx<'_>, n: Expr) -> Result<bool, Error> {
    let facts = ctx.facts(n)?;
    Ok(facts.is_finite_scalar() && facts.domain.standard.contains(StandardDomain::NATURALS))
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
