//! Euler's gamma function, with explicit poles and exact positive integral
//! and signed half-integral values. Other values stay symbolic.

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{
    Construction, Ctx, Error, ErrorKind, Expr, FactBits, Facts, FunctionId, RegistrationError,
    RegistryBuilder, RuleOutcome, StandardDomain,
};

use crate::{constants, descriptor, facts};

pub(super) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.function(descriptor("gamma", 1, Some(construct), Some(infer)))?;
    Ok(())
}

pub(super) fn infer(ctx: &Ctx<'_>, _: FunctionId, args: &[Expr]) -> Facts {
    let [z] = args else { return Facts::default() };
    if ctx
        .facts(*z)
        .is_ok_and(|f| facts::real(&f) && f.bits.contains(FactBits::POSITIVE))
    {
        facts::with_bits(
            StandardDomain::REALS,
            FactBits::POSITIVE | FactBits::NONZERO | FactBits::NONNEGATIVE,
        )
    } else {
        Facts::default()
    }
}

pub(super) fn construct(step: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = step.ctx();
    let &[arg] = step.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let Some(q) = facts::number(ctx, arg)? else {
        return Ok(RuleOutcome::Keep);
    };
    if q.is_integer() && q.signum() <= 0 {
        return Err(Error::new(
            ErrorKind::Undefined { condition: None },
            "gamma has a pole at every nonpositive integer",
        ));
    }
    let Some(n) = q.numerator().to_i64().filter(|n| (-128..=128).contains(n)) else {
        return Ok(RuleOutcome::Keep);
    };
    if q.is_integer() {
        let mut factorial = Integer::ONE;
        for k in 2..n {
            if k % 16 == 0 {
                ctx.check()?;
            }
            factorial = factorial.multiply(&Integer::from_i64(k), ctx.run())?;
        }
        step.cite("Verin.Rules.gammaNatural");
        return Ok(RuleOutcome::Replace(ctx.integer(factorial)?));
    }
    if q.denominator().to_i64() != Some(2) {
        return Ok(RuleOutcome::Keep);
    }
    let mut coefficient = Rational::ONE;
    let last = if n > 0 { n - 1 } else { -n };
    for k in (1..=last).step_by(2) {
        ctx.check()?;
        let factor = Rational::from_i128_ratio(i128::from(k), 2)?;
        coefficient = if n > 0 {
            coefficient.multiply(&factor, ctx.run())?
        } else {
            coefficient.divide(&factor.negate(), ctx.run())?
        };
    }
    let pi = constants::pi(ctx)?;
    let half = ctx.rational(Rational::new(
        Integer::ONE,
        Integer::from_i64(2),
        ctx.run(),
    )?)?;
    let result = ctx.multiply(ctx.rational(coefficient)?, ctx.power(pi, half)?)?;
    step.cite(if n > 0 {
        "Verin.Rules.gammaHalfNatural"
    } else {
        "Verin.Rules.gammaHalfNegative"
    });
    Ok(RuleOutcome::Replace(result))
}

/// The normalization at one is exact, unlike a numerical near-zero enclosure.
pub(super) fn log_construct(step: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let &[z] = step.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let ctx = step.ctx();
    let theorem = match facts::number(ctx, z)?
        .filter(Rational::is_integer)
        .and_then(|q| q.numerator().to_i64())
    {
        Some(1) => "Verin.Rules.logGammaOne",
        Some(2) => "Verin.Rules.logGammaTwo",
        _ => return Ok(RuleOutcome::Keep),
    };
    let zero = ctx.integer(Integer::ZERO)?;
    step.cite(theorem);
    Ok(RuleOutcome::Replace(zero))
}

/// The convergent argument endpoint has an exact value. This does not
/// select a value for shapes outside the half-plane of convergence.
pub(super) fn incomplete_at_zero(
    step: &mut Construction<'_, '_>,
    upper: bool,
) -> Result<RuleOutcome, Error> {
    let &[z, a] = step.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let ctx = step.ctx();
    if !ctx.facts(z)?.bits.contains(FactBits::ZERO) {
        return Ok(RuleOutcome::Keep);
    }
    let af = ctx.facts(a)?;
    if !af.is_finite_scalar() {
        return Ok(RuleOutcome::Keep);
    }
    let positive = |f: &Facts| f.is_finite_scalar() && f.bits.contains(FactBits::POSITIVE);
    if !positive(&af) {
        let Some(real) = ctx.registry().function("real_part") else {
            return Ok(RuleOutcome::Keep);
        };
        if !positive(ctx.facts(ctx.construct(real, &[a])?)?.as_ref()) {
            return Ok(RuleOutcome::Keep);
        }
    }
    let result = if upper {
        let Some(gamma) = ctx.registry().function("gamma_function") else {
            return Ok(RuleOutcome::Keep);
        };
        let complete = ctx.construct(gamma, &[a])?;
        step.cite("Verin.Rules.gammaUpperZero");
        complete
    } else {
        step.cite("Verin.Rules.gammaLowerZero");
        ctx.integer(Integer::ZERO)?
    };
    Ok(RuleOutcome::Replace(result))
}
