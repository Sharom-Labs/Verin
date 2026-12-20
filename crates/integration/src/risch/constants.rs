//! A polynomial exponential RDE over an exact constant extension.
use super::*;
use crate::build::Expressible;
use tower::{Decision, Obstruction};
use verin_kernel::FactBits;

/// A single nonzero logarithm of a positive rational is transcendental:
/// otherwise its exponential would be transcendental by Hermite–Lindemann.
/// Do not treat an arbitrary collection of logarithms as algebraically
/// independent, even if all the rational arguments are different.
fn certified_logarithm(b: &Builder<'_, '_>, e: Expr) -> Result<bool, Error> {
    let ctx = b.ctx;
    let NodeView::Call {
        function,
        arguments: &[a],
    } = ctx.view(e)?
    else {
        return Ok(false);
    };
    if function != B::Log.id() || a == b.integer(1)? {
        return Ok(false);
    }
    Ok(
        matches!(ctx.view(a)?, NodeView::Integer(_) | NodeView::Rational(_))
            && ctx.facts(a)?.bits.contains(FactBits::POSITIVE),
    )
}

pub(super) fn polynomial_exponential(
    b: &Builder<'_, '_>,
    e: Expr,
) -> Result<Decision<Expr>, Error> {
    let ctx = b.ctx;
    let x = b.variable;
    let mut dep = Dependence::new(x);
    let mut factors = args(ctx, e, B::Multiply)?;
    let mut selected = None;
    for (i, &t) in factors.iter().enumerate() {
        if let NodeView::Call {
            function,
            arguments: &[u],
        } = ctx.view(t)?
            && function == B::Exp.id()
            && dep.mentions(ctx, u)?
        {
            if selected.is_some() {
                return Ok(Decision::Unsupported);
            }
            selected = Some((i, t, u));
        }
    }
    let Some((i, t, u)) = selected else {
        return Ok(Decision::Unsupported);
    };
    let Some(parameters) = reading::parameters(ctx, &mut dep, u)? else {
        return Ok(Decision::Unsupported);
    };
    let &[c] = parameters.as_slice() else {
        return Ok(Decision::Unsupported);
    };
    if !certified_logarithm(b, c)? {
        return Ok(Decision::Unsupported);
    }
    factors.remove(i);
    let a = b.multiply(&factors)?;
    if !reading::parameters(ctx, &mut dep, a)?.is_some_and(|ps| ps.iter().all(|v| *v == c)) {
        return Ok(Decision::Unsupported);
    }
    let k = &K::new(ctx, 1);
    let read = |e| {
        let f = reading::read(k, &dep, &parameters, e)?;
        rational::lowest_terms(k, &f.numerator, &f.denominator)
    };
    let (argument, denominator) = read(u)?;
    if denominator.degree() != Some(0) {
        return Ok(Decision::Unsupported);
    }
    // Lowest terms gives a monic denominator. The logarithmic derivative
    // of any rational function in x vanishes at infinity, so no nonzero
    // integral multiple of a nonzero polynomial h can be one.
    let h = p::derivative(k, &argument)?;
    if h.is_zero() {
        return Ok(Decision::Unsupported);
    }
    let (a, d) = read(a)?;
    let (y, remainder) = base::reduce(k, &h, &a, &d)?;
    if let Some(degree) = remainder.degree() {
        return Ok(Decision::NonElementary(Obstruction::ExponentialRde {
            power: 1,
            degree,
        }));
    }
    let coefficient_builder = Builder {
        ctx,
        variable: x,
        parameters,
        real: b.real,
    };
    let write = |poly: &P| {
        let coefficients = poly
            .coefficients()
            .iter()
            .map(|c| k.expression(&coefficient_builder, c))
            .collect::<Result<Vec<_>, _>>()?;
        b.polynomial_at(&coefficients, x)
    };
    b.divide(b.multiply(&[t, write(&y)?])?, write(&d)?)
        .map(Decision::Elementary)
}
