//! Euler's gamma function, with explicit poles and exact positive integral
//! and signed half-integral values. Other values stay symbolic.

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{
    Construction, Ctx, Error, ErrorKind, Expr, FactBits, Facts, FunctionId, PropertyValue,
    RegistrationError, RegistryBuilder, RuleOutcome, StandardDomain, Value,
};

use crate::{constants, descriptor, facts};

pub(super) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let id = builder.function(descriptor("gamma", 1, Some(construct), Some(infer)))?;
    let defined_where = builder.property_key(verin_core_functions::DEFINED_WHERE_NONZERO);
    builder.function_property(
        id,
        defined_where,
        PropertyValue::Native(nonzero_where_defined),
    )
}

/// The [`DEFINED_WHERE_NONZERO`](verin_core_functions::DEFINED_WHERE_NONZERO)
/// hook: gamma is defined at every positive real. Elsewhere its poles, the
/// nonpositive integers, are not the zeros of a value worth showing.
pub(super) fn nonzero_where_defined(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let &[Value::Expr(z)] = arguments else {
        return Ok(Value::Nothing);
    };
    let known = ctx.facts(z)?;
    Ok(
        if facts::real(&known) && known.bits.contains(FactBits::POSITIVE) {
            Value::Expr(ctx.integer(Integer::ONE)?)
        } else {
            Value::Nothing
        },
    )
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

/// Exact digamma shifts about 1 and positive-integer polygamma values
/// in terms of zeta. The value at order zero and x=1 is kept as the
/// reference value; no new named constant is needed.
pub(super) fn polygamma_construct(step: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let &[x, n] = step.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let ctx = step.ctx();
    let Some(x) = facts::number(ctx, x)? else {
        return Ok(RuleOutcome::Keep);
    };
    let Some(n @ 0..=16) = facts::number(ctx, n)?
        .filter(Rational::is_integer)
        .and_then(|n| n.numerator().to_i64())
    else {
        return Ok(RuleOutcome::Keep);
    };
    let int = |v| ctx.integer(Integer::from_i64(v));
    if n == 0 && x.denominator().to_i64() == Some(2) {
        let Some(p @ -127..=127) = x.numerator().to_i64() else {
            return Ok(RuleOutcome::Keep);
        };
        let log_two = ctx.construct_builtin(verin_kernel::BuiltinFunction::Log, &[int(2)?])?;
        let base = ctx.add(
            ctx.construct(step.function(), &[int(1)?, int(0)?])?,
            ctx.multiply(int(-2)?, log_two)?,
        )?;
        let mut correction = Rational::ZERO;
        for k in (1..p.max(1)).step_by(2) {
            ctx.check()?;
            correction =
                correction.add(&Rational::from_i128_ratio(2, i128::from(k))?, ctx.run())?;
        }
        for k in (p..0).step_by(2) {
            ctx.check()?;
            correction =
                correction.add(&Rational::from_i128_ratio(2, i128::from(-k))?, ctx.run())?;
        }
        return Ok(RuleOutcome::Replace(
            ctx.add(base, ctx.rational(correction)?)?,
        ));
    }
    let Some(x @ 1..=128) = x.is_integer().then(|| x.numerator().to_i64()).flatten() else {
        return Ok(RuleOutcome::Keep);
    };
    if (x == 1 && n == 0) || (n > 0 && x > 8) {
        return Ok(RuleOutcome::Keep);
    }
    let mut harmonic = Rational::ZERO;
    for k in 1..x {
        ctx.check()?;
        let reciprocal = Rational::from_i128_ratio(1, i128::from(k))?;
        harmonic = harmonic.add(&reciprocal.power(n + 1, ctx.run())?, ctx.run())?;
    }
    if n == 0 {
        let base = ctx.construct(step.function(), &[int(1)?, int(0)?])?;
        return Ok(RuleOutcome::Replace(
            ctx.add(base, ctx.rational(harmonic)?)?,
        ));
    }
    let zeta = ctx
        .registry()
        .function("zeta_function")
        .expect("registered zeta");
    let value = ctx.add(
        ctx.construct(zeta, &[int(n + 1)?])?,
        ctx.rational(harmonic.negate())?,
    )?;
    let mut factorial = Integer::from_i64(if n % 2 == 0 { -1 } else { 1 });
    for k in 2..=n {
        factorial = factorial.multiply(&Integer::from_i64(k), ctx.run())?;
    }
    Ok(RuleOutcome::Replace(
        ctx.multiply(ctx.integer(factorial)?, value)?,
    ))
}
