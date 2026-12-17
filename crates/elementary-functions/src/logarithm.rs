//! `log`, Mathlib's principal `Complex.log` but undefined at zero: exact
//! values and `log(exp z) = z` where `-π < Im z ≤ π` is provable.

use cedar_arithmetic::{Integer, Rational};
use cedar_kernel::{BuiltinFunction, Construction, Error, FactBits, NodeView, RuleOutcome};

use crate::angles::split;
use crate::constants::{Constant, constant, imaginary, pi};
use crate::facts::{eligible, number, real};
use crate::guards::undefined;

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
        let zero = ctx.integer(Integer::ZERO)?;
        let condition = ctx.construct_builtin(BuiltinFunction::NotEqual, &[argument, zero])?;
        return Err(undefined(Some(condition), "log is undefined at zero"));
    }
    if let Some(value) = number(ctx, argument)? {
        if value == Rational::from_integer(Integer::ONE) {
            construction.cite("Cedar.Rules.logOne");
            return Ok(RuleOutcome::Replace(ctx.integer(Integer::ZERO)?));
        }
        if value == Rational::from_integer(Integer::from_i64(-1)) {
            construction.cite("Cedar.Rules.logMinusOne");
            return Ok(RuleOutcome::Replace(
                ctx.multiply(pi(ctx)?, imaginary(ctx)?)?,
            ));
        }
        return Ok(RuleOutcome::Keep);
    }
    if constant(ctx, argument)? == Some(Constant::Euler) {
        construction.cite("Cedar.Rules.logE");
        return Ok(RuleOutcome::Replace(ctx.integer(Integer::ONE)?));
    }
    let NodeView::Call {
        function,
        arguments: [exponent],
    } = ctx.view(argument)?
    else {
        return Ok(RuleOutcome::Keep);
    };
    if function != BuiltinFunction::Exp.id() {
        return Ok(RuleOutcome::Keep);
    }
    let exponent = *exponent;
    if real(&*ctx.facts(exponent)?) {
        construction.cite("Cedar.Rules.logExpReal");
        return Ok(RuleOutcome::Replace(exponent));
    }
    // exponent = real terms + q·π·i with -1 < q ≤ 1: its imaginary part is
    // q·π, inside the principal strip.
    let angle = split(ctx, exponent, true, 2)?;
    if !angle.found || angle.dropped {
        return Ok(RuleOutcome::Keep);
    }
    let minus_one = Rational::from_integer(Integer::from_i64(-1));
    let one = Rational::from_integer(Integer::ONE);
    if angle.multiple <= minus_one || angle.multiple > one {
        return Ok(RuleOutcome::Keep);
    }
    for &term in &angle.rest {
        if !real(&*ctx.facts(term)?) {
            return Ok(RuleOutcome::Keep);
        }
    }
    construction.cite("Cedar.Rules.logExpShift");
    construction.cite("Cedar.Rules.realAdd");
    Ok(RuleOutcome::Replace(exponent))
}
