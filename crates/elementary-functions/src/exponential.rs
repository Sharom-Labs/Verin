//! `exp`: exact values, `exp(log x) = x`, and periodicity in `2πi`.

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{BuiltinFunction, Construction, Error, FactBits, NodeView, RuleOutcome};

use crate::angles::{leaf, rebuild, reduce, split};
use crate::constants::euler;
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
        if let Some(result) = verin_core_functions::rounded_function(
            ctx,
            construction.function(),
            construction.arguments(),
        )? {
            return Ok(RuleOutcome::Replace(result));
        }
        if facts.bits.contains(verin_kernel::FactBits::HAS_INFINITY) {
            return crate::infinite::at_infinity(
                construction,
                crate::infinite::Function::Exp,
                argument,
            );
        }
        return Ok(RuleOutcome::Keep);
    }
    if facts.bits.contains(FactBits::ZERO) {
        construction.cite("Verin.Rules.expZero");
        return Ok(RuleOutcome::Replace(ctx.integer(Integer::ONE)?));
    }
    if number(ctx, argument)?.is_some_and(|value| value == integer_one()) {
        construction.cite("Verin.Rules.expOne");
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
        construction.cite("Verin.Rules.expLog");
        construction.cite("Verin.Rules.logDomain");
        return Ok(RuleOutcome::Replace(*inner));
    }
    let angle = split(ctx, argument, true, 2)?;
    if !angle.found && !angle.dropped {
        return Ok(RuleOutcome::Keep);
    }
    let (multiple, periods) = reduce(ctx, &angle.multiple, 2)?;
    let periodic = angle.dropped || !periods.is_zero();
    if periodic {
        construction.cite("Verin.Rules.expPeriodic");
        if angle.dropped {
            construction.cite("Verin.Rules.integerMultiply");
        }
    }
    let exponential = |e| ctx.construct_builtin(BuiltinFunction::Exp, &[e]);
    let rest = || -> Result<_, Error> { ctx.construct_builtin(BuiltinFunction::Add, &angle.rest) };
    if multiple.is_zero() {
        return Ok(RuleOutcome::Replace(exponential(rest()?)?));
    }
    // exp(qπi) = (-1)^q, which power construction reduces to ±(-1)^f.
    if angle.rest.is_empty() {
        construction.cite("Verin.Rules.expMinusOnePower");
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        return Ok(RuleOutcome::Replace(
            ctx.power(minus_one, leaf(ctx, &multiple)?)?,
        ));
    }
    if multiple == Rational::from_integer(Integer::ONE) {
        construction.cite("Verin.Rules.expAntiperiodic");
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        return Ok(RuleOutcome::Replace(
            ctx.multiply(minus_one, exponential(rest()?)?)?,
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

fn integer_one() -> Rational {
    Rational::from_integer(Integer::ONE)
}
