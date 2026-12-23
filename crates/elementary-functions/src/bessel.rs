//! Exact cylindrical Bessel connections and Airy origin values.

use verin_kernel::{
    BuiltinFunction as B, Construction, Error, FactBits, Integer, NodeView, RegistrationError,
    RegistryBuilder, RuleOutcome,
};

pub(super) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.function(super::descriptor("bessel_j", 2, Some(construct), None))?;
    Ok(())
}

fn construct(step: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = step.ctx();
    let &[order, arg] = step.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    if let NodeView::Integer(n) = ctx.view(order)?
        && matches!(ctx.view(arg)?, NodeView::Integer(x) if x.signum() == 0)
    {
        step.cite("Verin.Rules.besselJAtZero");
        return Ok(RuleOutcome::Replace(ctx.integer(if n.signum() == 0 {
            Integer::ONE
        } else {
            Integer::ZERO
        })?));
    }
    Ok(RuleOutcome::Keep)
}

/// Preserve the exact normalization, not a rounded enclosure, at the origin.
pub(super) fn airy_origin(c: &mut Construction<'_, '_>, bi: bool) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let &[x] = c.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    if !matches!(ctx.view(x)?, NodeView::Integer(n) if n.is_zero()) {
        return Ok(RuleOutcome::Keep);
    }
    let fraction = |n, d| ctx.rational(verin_kernel::Rational::from_i128_ratio(n, d)?);
    let f = ctx
        .registry()
        .function("gamma_function")
        .expect("registered gamma");
    let three = ctx.integer(Integer::from_i64(3))?;
    let two_thirds = fraction(2, 3)?;
    let denominator = ctx.multiply(
        ctx.power(three, two_thirds)?,
        ctx.construct(f, &[two_thirds])?,
    )?;
    let mut value = ctx.power(denominator, ctx.integer(Integer::from_i64(-1))?)?;
    if bi {
        value = ctx.multiply(ctx.power(three, fraction(1, 2)?)?, value)?;
    }
    c.cite(if bi {
        "Verin.Rules.airyBiZero"
    } else {
        "Verin.Rules.airyAiZero"
    });
    Ok(RuleOutcome::Replace(value))
}

/// The approved cylindrical J head shares the legacy normalization at zero.
pub(super) fn cylindrical_j(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let &[x, order] = c.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let NodeView::Integer(n) = ctx.view(order)? else {
        return cylindrical_half(c, HalfFamily::J);
    };
    if matches!(ctx.view(x)?, NodeView::Integer(x) if x.is_zero()) {
        let value = ctx.integer(if n.is_zero() {
            Integer::ONE
        } else {
            Integer::ZERO
        })?;
        c.cite("Verin.Rules.besselJAtZero");
        return Ok(RuleOutcome::Replace(value));
    }
    if n.is_negative() {
        let odd = !n
            .divide_floor(&Integer::from_i64(2), ctx.run())?
            .1
            .is_zero();
        let positive = ctx.integer(n.negate())?;
        let mut value = ctx.construct(c.function(), &[x, positive])?;
        if odd {
            value = ctx.multiply(ctx.integer(Integer::from_i64(-1))?, value)?;
        }
        c.cite("Verin.Rules.besselJNegativeOrder");
        return Ok(RuleOutcome::Replace(value));
    }
    Ok(RuleOutcome::Keep)
}

#[derive(Clone, Copy)]
pub(super) enum HalfFamily {
    J,
    Y,
    I,
    K,
}

/// Exact bounded half-order reductions on the certified positive real axis. For an
/// undecided argument keep the principal head, rather than transferring
/// its slit or origin exclusions to a totalized elementary expression.
pub(super) fn cylindrical_half(
    c: &mut Construction<'_, '_>,
    family: HalfFamily,
) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let &[x, order] = c.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let NodeView::Rational(order) = ctx.view(order)? else {
        return Ok(RuleOutcome::Keep);
    };
    let Some(mut twice_order) = order
        .numerator()
        .to_i64()
        .filter(|n| n.unsigned_abs() <= 33)
    else {
        return Ok(RuleOutcome::Keep);
    };
    if order.denominator().to_i64() != Some(2) || !ctx.facts(x)?.bits.contains(FactBits::POSITIVE) {
        return Ok(RuleOutcome::Keep);
    }
    let int = |n| ctx.integer(Integer::from_i64(n));
    let unary = |name: &str| {
        let id = ctx
            .registry()
            .function(name)
            .expect("registered elementary function");
        ctx.construct(id, &[x])
    };
    let minus = int(-1)?;
    let two = int(2)?;
    let pi = ctx.construct(ctx.registry().function("pi").expect("registered pi"), &[])?;
    if matches!(family, HalfFamily::K) {
        twice_order = twice_order.abs();
    }
    let base = |sign| -> Result<_, Error> {
        Ok(match (family, sign) {
            (HalfFamily::J, -1) => ctx.construct_builtin(B::Cos, &[x])?,
            (HalfFamily::J, _) | (HalfFamily::Y, -1) => ctx.construct_builtin(B::Sin, &[x])?,
            (HalfFamily::Y, _) => ctx.multiply(minus, ctx.construct_builtin(B::Cos, &[x])?)?,
            (HalfFamily::I, -1) => unary("cosh")?,
            (HalfFamily::I, _) => unary("sinh")?,
            (HalfFamily::K, _) => ctx.construct_builtin(B::Exp, &[ctx.multiply(minus, x)?])?,
        })
    };
    // Walk away from zero; the signed order matters for J and Y. The
    // I recurrence changes direction and sign together, and K is even
    // in order, so their updates do not depend on the direction.
    let direction = twice_order.signum();
    let mut value = base(direction)?;
    if twice_order.unsigned_abs() > 1 {
        let mut adjacent = base(-direction)?;
        let inverse = ctx.power(x, minus)?;
        for k in 0..(twice_order.abs() - 1) / 2 {
            ctx.check()?;
            let weight = ctx.multiply(int(2 * k + 1)?, inverse)?;
            let multiple = ctx.multiply(weight, value)?;
            let next = match family {
                HalfFamily::J | HalfFamily::Y => {
                    let signed = if direction < 0 {
                        ctx.multiply(minus, multiple)?
                    } else {
                        multiple
                    };
                    ctx.add(signed, ctx.multiply(minus, adjacent)?)?
                }
                HalfFamily::I => ctx.add(adjacent, ctx.multiply(minus, multiple)?)?,
                HalfFamily::K => ctx.add(adjacent, multiple)?,
            };
            adjacent = value;
            value = next;
        }
    }
    let (numerator, denominator) = if matches!(family, HalfFamily::K) {
        (pi, two)
    } else {
        (two, pi)
    };
    let reciprocal = ctx.power(ctx.multiply(denominator, x)?, minus)?;
    let factor = ctx.construct_builtin(B::Sqrt, &[ctx.multiply(numerator, reciprocal)?])?;
    Ok(RuleOutcome::Replace(ctx.multiply(factor, value)?))
}
