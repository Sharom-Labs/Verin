//! `exp`: exact values, `exp(log x) = x`, and periodicity in `2πi`.

use cedar_arithmetic::Integer;
use cedar_kernel::{BuiltinFunction, Construction, Error, FactBits, NodeView, RuleOutcome};

use crate::angles::{rebuild, reduce, split};
use crate::constants::{euler, imaginary};
use crate::facts::{eligible, number};
use crate::guards::require_nonzero;

pub(crate) fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let [argument] = construction.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let argument = *argument;
    let facts = ctx.facts(argument)?;
    if !eligible(&facts) {
        return Ok(RuleOutcome::Keep);
    }
    if facts.bits.contains(FactBits::ZERO) {
        construction.cite("Cedar.Rules.expZero");
        return Ok(RuleOutcome::Replace(ctx.integer(Integer::ONE)?));
    }
    if number(ctx, argument)?.is_some_and(|value| value == integer_one()) {
        construction.cite("Cedar.Rules.expOne");
        return Ok(RuleOutcome::Replace(euler(ctx)?));
    }
    if let NodeView::Call {
        function,
        arguments: [inner],
    } = ctx.view(argument)?
        && function == BuiltinFunction::Log.id()
    {
        // exp(log x) = x loses log's requirement x ≠ 0.
        require_nonzero(construction, *inner, "log is undefined at zero")?;
        construction.cite("Cedar.Rules.expLog");
        construction.cite("Cedar.Rules.logDomain");
        return Ok(RuleOutcome::Replace(*inner));
    }
    let angle = split(ctx, argument, true, 2)?;
    if !angle.found && !angle.dropped {
        return Ok(RuleOutcome::Keep);
    }
    let (multiple, periods) = reduce(ctx, &angle.multiple, 2)?;
    let periodic = angle.dropped || !periods.is_zero();
    if periodic {
        construction.cite("Cedar.Rules.expPeriodic");
        if angle.dropped {
            construction.cite("Cedar.Rules.integerMultiply");
        }
    }
    let half = |n: i64| -> Result<bool, Error> {
        Ok(multiple
            == cedar_arithmetic::Rational::new(
                Integer::from_i64(n),
                Integer::from_i64(2),
                ctx.run(),
            )?)
    };
    let minus_one = || ctx.integer(Integer::from_i64(-1));
    let rest = || -> Result<_, Error> { ctx.construct_builtin(BuiltinFunction::Add, &angle.rest) };
    let exponential = |e| ctx.construct_builtin(BuiltinFunction::Exp, &[e]);
    if multiple.is_zero() {
        return Ok(RuleOutcome::Replace(exponential(rest()?)?));
    }
    if half(2)? {
        construction.cite("Cedar.Rules.expAntiperiodic");
        return Ok(RuleOutcome::Replace(
            ctx.multiply(minus_one()?, exponential(rest()?)?)?,
        ));
    }
    if angle.rest.is_empty() && half(1)? {
        construction.cite("Cedar.Rules.expHalfPi");
        return Ok(RuleOutcome::Replace(imaginary(ctx)?));
    }
    if angle.rest.is_empty() && half(-1)? {
        construction.cite("Cedar.Rules.expNegativeHalfPi");
        return Ok(RuleOutcome::Replace(
            ctx.multiply(minus_one()?, imaginary(ctx)?)?,
        ));
    }
    if !periodic {
        return Ok(RuleOutcome::Keep);
    }
    Ok(RuleOutcome::Replace(exponential(rebuild(
        ctx,
        &multiple,
        &angle.rest,
        true,
    )?)?))
}

fn integer_one() -> cedar_arithmetic::Rational {
    cedar_arithmetic::Rational::from_integer(Integer::ONE)
}
