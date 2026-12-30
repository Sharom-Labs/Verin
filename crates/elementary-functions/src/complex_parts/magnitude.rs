//! `abs`, the magnitude `|z|` (Mathlib's `‖z‖`).
//!
//! | Input → result | Evidence | Lean |
//! |---|---|---|
//! | `abs t → t` | `t` nonnegative real (numbers, `π`, `abs`, squares of reals) | `absNonnegative` |
//! | `abs t → -t` | `t` nonpositive real | `absNonpositive` |
//! | `abs(a + bⅈ) → (a² + b²)^(1/2)` | exact rationals `a`, `b ≠ 0`; canonical radicals | `absGaussian` |
//! | `abs(∏ fᵢ) → ∏ abs(fᵢ)` | always | `absMultiply` |
//! | `abs(b^w) → abs(b)^w` | `w` real | `absRealPower` |
//! | `abs(exp z) → exp(real_part z)` | always | `absExp` |
//! | `abs(conjugate z) → abs z` | always | `absConjugate` |
//! | `abs(sign z) → 1` | `z` nonzero; keeps `z`'s definedness | `absSignNonzero` |
//! | `abs(s) → abs(-s)` | sum `s` leading with a negative term | `absNegate` |

use verin_arithmetic::Rational;
use verin_kernel::{
    BuiltinFunction, Construction, Error, ErrorKind, FactBits, Integer, NodeView, RuleOutcome,
};

use super::definedness::require_defined;
use super::gaussian;
use super::negation::negated_sum;
use super::{Component, build, part_of};
use crate::facts::{eligible, nonzero, real};

pub(crate) fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let [argument] = construction.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let argument = *argument;
    let facts = ctx.facts(argument)?;
    if facts
        .domain
        .shape
        .as_ref()
        .is_some_and(|shape| shape.0.len() == 1)
    {
        return Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "argument".into(),
            },
            "use u.norm() for a vector's length; magnitude takes a scalar",
        ));
    }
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
                crate::infinite::Function::Magnitude,
                argument,
            );
        }
        return Ok(RuleOutcome::Keep);
    }
    if real(&facts) {
        if facts
            .bits
            .contains(FactBits::NONNEGATIVE | FactBits::POSITIVE | FactBits::ZERO)
        {
            construction.cite("Verin.Rules.absNonnegative");
            return Ok(RuleOutcome::Replace(argument));
        }
        if facts
            .bits
            .contains(FactBits::NONPOSITIVE | FactBits::NEGATIVE)
        {
            construction.cite("Verin.Rules.absNonpositive");
            let minus_one = ctx.integer(Integer::from_i64(-1))?;
            return Ok(RuleOutcome::Replace(ctx.multiply(minus_one, argument)?));
        }
    }
    if let Some(value) = gaussian::read(ctx, argument)? {
        construction.cite("Verin.Rules.absGaussian");
        let run = ctx.run();
        let square = value
            .real
            .multiply(&value.real, run)?
            .add(&value.imaginary.multiply(&value.imaginary, run)?, run)?;
        let half = Rational::new(Integer::ONE, Integer::from_i64(2), run)?;
        return Ok(RuleOutcome::Replace(
            ctx.power(crate::angles::leaf(ctx, &square)?, ctx.rational(half)?)?,
        ));
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(argument)?
    else {
        return Ok(RuleOutcome::Keep);
    };
    if function == BuiltinFunction::Multiply.id() {
        let mut factors = Vec::with_capacity(arguments.len());
        for &factor in arguments {
            if !eligible(&*ctx.facts(factor)?) {
                return Ok(RuleOutcome::Keep);
            }
            factors.push(build(ctx, Component::Magnitude, factor)?);
        }
        construction.cite("Verin.Rules.absMultiply");
        // |t| is defined exactly where t is, for each factor and base.
        return Ok(RuleOutcome::ReplaceMatched(
            ctx.construct_builtin(BuiltinFunction::Multiply, &factors)?,
        ));
    }
    if function == BuiltinFunction::Power.id() {
        let [base, exponent] = arguments else {
            return Ok(RuleOutcome::Keep);
        };
        if !real(&*ctx.facts(*exponent)?) || !eligible(&*ctx.facts(*base)?) {
            return Ok(RuleOutcome::Keep);
        }
        construction.cite("Verin.Rules.absRealPower");
        let magnitude = build(ctx, Component::Magnitude, *base)?;
        return Ok(RuleOutcome::ReplaceMatched(
            ctx.power(magnitude, *exponent)?,
        ));
    }
    if function == BuiltinFunction::Exp.id() {
        construction.cite("Verin.Rules.absExp");
        let real_part = build(ctx, Component::RealPart, arguments[0])?;
        return Ok(RuleOutcome::Replace(
            ctx.construct_builtin(BuiltinFunction::Exp, &[real_part])?,
        ));
    }
    if function == BuiltinFunction::Add.id() {
        if let Some(negated) = negated_sum(ctx, argument)? {
            construction.cite("Verin.Rules.absNegate");
            return Ok(RuleOutcome::Replace(build(
                ctx,
                Component::Magnitude,
                negated,
            )?));
        }
        return Ok(RuleOutcome::Keep);
    }
    match part_of(ctx, function) {
        Some(Component::Conjugate) => {
            construction.cite("Verin.Rules.absConjugate");
            Ok(RuleOutcome::ReplaceMatched(build(
                ctx,
                Component::Magnitude,
                arguments[0],
            )?))
        }
        Some(Component::Sign)
            if nonzero(ctx.facts(arguments[0])?.bits)
                && require_defined(construction, arguments[0])? =>
        {
            construction.cite("Verin.Rules.absSignNonzero");
            Ok(RuleOutcome::Replace(ctx.integer(Integer::ONE)?))
        }
        _ => Ok(RuleOutcome::Keep),
    }
}
