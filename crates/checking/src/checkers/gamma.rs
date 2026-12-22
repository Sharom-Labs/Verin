//! Exact instances of recurrence, reflection and duplication for Gamma.
//! Match the supplied relation and domain independently
//! of the generator's orientation and profitability tests.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, FactBits, FunctionId, Integer, NodeView, Rational,
    StandardDomain,
};

pub(super) fn identity(ctx: &Ctx<'_>, parts: &[Expr], output: Expr) -> Result<bool, Error> {
    if !matches!(parts.len(), 2 | 3) {
        return Ok(false);
    }
    let mut gamma = None;
    for &part in parts {
        if let NodeView::Call { function, .. } = ctx.view(part)?
            && is_gamma(ctx, function)
        {
            gamma = Some(function);
            break;
        }
    }
    if let &[a, b] = parts {
        for (numerator, denominator) in [(a, b), (b, a)] {
            if let NodeView::Call {
                function,
                arguments: [n],
            } = ctx.view(numerator)?
                && super::has_name(ctx, function, "factorial")
                && let Some(gamma) = ctx.registry().function("gamma")
                && let Some(&[base, exponent]) = args(ctx, denominator, B::Power.id())?
                && matches!(ctx.view(exponent)?, NodeView::Integer(k) if k.to_i64() == Some(-1))
            {
                let facts = ctx.facts(*n)?;
                if !facts.is_finite_scalar()
                    || !facts.domain.standard.contains(StandardDomain::NATURALS)
                {
                    continue;
                }
                if base == *n && arg(ctx, output, gamma)? == Some(*n) {
                    return Ok(true);
                }
                if gamma_argument(ctx, base)? == Some(*n) {
                    let condition =
                        ctx.construct_builtin(B::NotEqual, &[*n, ctx.integer(Integer::ZERO)?])?;
                    return Ok(
                        if facts.bits.contains(FactBits::NONZERO | FactBits::POSITIVE) {
                            output == *n
                        } else {
                            output == ctx.guarded(*n, &[condition])?
                        },
                    );
                }
            }
        }
    }
    let Some(gamma) = gamma else { return Ok(false) };
    let one = || ctx.integer(Integer::ONE);
    let minus_one = || ctx.integer(Integer::from_i64(-1));
    let at = |e| arg(ctx, e, gamma);
    let half = || {
        ctx.rational(Rational::new(
            Integer::ONE,
            Integer::from_i64(2),
            ctx.run(),
        )?)
    };
    if let &[a, b] = parts {
        let (value, conditions) = super::split_guards(ctx, output)?;
        if ctx.facts(value)?.is_finite_scalar() {
            for (n, d) in [(a, b), (b, a)] {
                if let Some(x) = at(n)?
                    && let Some(&[base, exponent]) = args(ctx, d, B::Power.id())?
                    && matches!(ctx.view(exponent)?, NodeView::Integer(n) if n.to_i64() == Some(-1))
                    && at(base)? == Some(value)
                    && x == ctx.add(value, one()?)?
                {
                    if conditions.is_empty() && positive_real(ctx, value)? {
                        return Ok(true);
                    }
                    if let Some(naturals) = ctx.registry().function("Naturals") {
                        let negative = ctx.multiply(minus_one()?, value)?;
                        let member = ctx.construct_builtin(
                            B::Element,
                            &[negative, ctx.construct(naturals, &[])?],
                        )?;
                        let domain = ctx.construct_builtin(B::Not, &[member])?;
                        return Ok(ctx.guarded(value, &[domain])? == output);
                    }
                }
            }
        }
        if let (Some(a), Some(b)) = (at(a)?, at(b)?)
            && positive_real(ctx, a)?
            && positive_real(ctx, b)?
            && ctx.add(a, b)? == one()?
            && let Some(pi) = ctx.registry().function("pi")
        {
            let pi = ctx.construct(pi, &[])?;
            for z in [a, b] {
                let wave = ctx.construct_builtin(B::Sin, &[ctx.multiply(pi, z)?])?;
                if output == ctx.multiply(pi, ctx.power(wave, minus_one()?)?)? {
                    return Ok(true);
                }
            }
        }
    } else if parts.len() == 3
        && let Some(&[p, q]) = args(ctx, output, B::Multiply.id())?
        && let (Some(a), Some(b)) = (at(p)?, at(q)?)
        && let Some(pi) = ctx.registry().function("pi")
    {
        let two = ctx.integer(Integer::from_i64(2))?;
        let h = half()?;
        for (z, w) in [(a, b), (b, a)] {
            if positive_real(ctx, z)? && ctx.add(z, h)? == w {
                let t = ctx.multiply(two, z)?;
                let exponent = ctx.add(one()?, ctx.multiply(minus_one()?, t)?)?;
                let side = ctx.construct_builtin(
                    B::Multiply,
                    &[
                        ctx.construct(gamma, &[t])?,
                        ctx.power(two, exponent)?,
                        ctx.power(ctx.construct(pi, &[])?, h)?,
                    ],
                )?;
                if args(ctx, side, B::Multiply.id())? == Some(parts) {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

fn is_gamma(ctx: &Ctx<'_>, head: FunctionId) -> bool {
    super::has_name(ctx, head, "gamma") || super::has_name(ctx, head, "gamma_function")
}

fn gamma_argument(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Expr>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: &[z],
        } if is_gamma(ctx, function) => Some(z),
        _ => None,
    })
}

fn positive_real(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let f = ctx.facts(e)?;
    Ok(f.is_finite_scalar()
        && f.bits.contains(FactBits::POSITIVE)
        && f.domain.standard.contains(
            StandardDomain::REALS
                | StandardDomain::RATIONALS
                | StandardDomain::INTEGERS
                | StandardDomain::NATURALS,
        ))
}

fn arg(ctx: &Ctx<'_>, e: Expr, id: FunctionId) -> Result<Option<Expr>, Error> {
    Ok(match args(ctx, e, id)? {
        Some(&[x]) => Some(x),
        _ => None,
    })
}

fn args<'w>(ctx: &Ctx<'w>, e: Expr, id: FunctionId) -> Result<Option<&'w [Expr]>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == id => Some(arguments),
        _ => None,
    })
}
