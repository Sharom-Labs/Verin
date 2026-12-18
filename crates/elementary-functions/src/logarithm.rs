//! `log`, Mathlib's principal `Complex.log` but undefined at zero: exact
//! values and `log(exp z) = z` where `-π < Im z ≤ π` is provable.

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Error, Expr, FactBits, NodeView, RuleOutcome,
};

use crate::angles::{leaf, split};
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
                crate::infinite::Function::Log,
                argument,
            );
        }
        return Ok(RuleOutcome::Keep);
    }
    if facts.bits.contains(FactBits::ZERO) {
        let zero = ctx.integer(Integer::ZERO)?;
        let condition = ctx.construct_builtin(BuiltinFunction::NotEqual, &[argument, zero])?;
        return Err(undefined(Some(condition), "log is undefined at zero"));
    }
    if let Some(value) = number(ctx, argument)? {
        if value == Rational::from_integer(Integer::ONE) {
            construction.cite("Verin.Rules.logOne");
            return Ok(RuleOutcome::Replace(ctx.integer(Integer::ZERO)?));
        }
        if value == Rational::from_integer(Integer::from_i64(-1)) {
            construction.cite("Verin.Rules.logMinusOne");
            return Ok(RuleOutcome::Replace(
                ctx.multiply(pi(ctx)?, imaginary(ctx)?)?,
            ));
        }
        return Ok(RuleOutcome::Keep);
    }
    if constant(ctx, argument)? == Some(Constant::Euler) {
        construction.cite("Verin.Rules.logE");
        return Ok(RuleOutcome::Replace(ctx.integer(Integer::ONE)?));
    }
    if let Some((multiple, theorem)) = minus_one_angle(ctx, argument)? {
        construction.cite(theorem);
        let factors = [leaf(ctx, &multiple)?, pi(ctx)?, imaginary(ctx)?];
        return Ok(RuleOutcome::Replace(
            ctx.construct_builtin(BuiltinFunction::Multiply, &factors)?,
        ));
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
        construction.cite("Verin.Rules.logExpReal");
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
    construction.cite("Verin.Rules.logExpShift");
    construction.cite("Verin.Rules.realAdd");
    Ok(RuleOutcome::Replace(exponent))
}

/// `q` with `argument = exp(qπi)` and `-1 < q ≤ 1`, so `log(argument) =
/// qπi`: `(-1)^f` with rational `f ∈ (-1, 1]` gives `q = f`, and
/// `-(-1)^f` with `f ∈ (0, 2]` gives `q = f - 1`. With the theorem.
fn minus_one_angle(
    ctx: &Ctx<'_>,
    argument: Expr,
) -> Result<Option<(Rational, &'static str)>, Error> {
    let one = Rational::from_integer(Integer::ONE);
    if let Some(f) = minus_one_exponent(ctx, argument)? {
        let inside = f > one.negate() && f <= one;
        return Ok(inside.then_some((f, "Verin.Rules.logMinusOnePower")));
    }
    let NodeView::Call {
        function,
        arguments: &[sign, power],
    } = ctx.view(argument)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Multiply.id() || number(ctx, sign)? != Some(one.negate()) {
        return Ok(None);
    }
    let Some(f) = minus_one_exponent(ctx, power)? else {
        return Ok(None);
    };
    if f.numerator().signum() <= 0 || f > Rational::from_integer(Integer::from_i64(2)) {
        return Ok(None);
    }
    let shifted = f.subtract(&one, ctx.run())?;
    Ok(Some((shifted, "Verin.Rules.logNegatedMinusOnePower")))
}

/// The rational exponent `f` when `e` is `(-1)^f`.
fn minus_one_exponent(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    let NodeView::Call {
        function,
        arguments: &[base, exponent],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    let minus_one = Rational::from_integer(Integer::from_i64(-1));
    if function != BuiltinFunction::Power.id() || number(ctx, base)? != Some(minus_one) {
        return Ok(None);
    }
    number(ctx, exponent)
}
