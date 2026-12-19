//! Euler's gamma function, with explicit poles and exact positive integral
//! and half-integral values. Other values stay symbolic.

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

fn infer(ctx: &Ctx<'_>, _: FunctionId, args: &[Expr]) -> Facts {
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

fn construct(step: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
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
    let Some(n) = q.numerator().to_i64().filter(|n| (1..=128).contains(n)) else {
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
    for k in (1..n).step_by(2) {
        if k % 16 == 1 {
            ctx.check()?;
        }
        let factor = Rational::new(Integer::from_i64(k), Integer::from_i64(2), ctx.run())?;
        coefficient = coefficient.multiply(&factor, ctx.run())?;
    }
    let pi = ctx.construct(
        ctx.registry()
            .function(constants::PI)
            .expect("registered with gamma"),
        &[],
    )?;
    let half = ctx.rational(Rational::new(
        Integer::ONE,
        Integer::from_i64(2),
        ctx.run(),
    )?)?;
    let result = ctx.multiply(ctx.rational(coefficient)?, ctx.power(pi, half)?)?;
    step.cite("Verin.Rules.gammaHalfNatural");
    Ok(RuleOutcome::Replace(result))
}
