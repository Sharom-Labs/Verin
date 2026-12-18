//! `sign`: `z/|z|` for `z ≠ 0` and `sign(0) = 0` (SymPy's and
//! Mathematica's `sign`; for reals, Mathlib's `SignType.sign`).
//!
//! | Input → result | Evidence | Lean |
//! |---|---|---|
//! | `sign t → 1`, `-1`, `0` | `t` positive, negative, zero real; keeps `t`'s definedness | `signPositive`, `signNegative`, `signZero` |
//! | `sign(a + bⅈ) → (a + bⅈ)/(a² + b²)^(1/2)` | exact rationals, `b ≠ 0` | `signGaussian` |
//! | `sign(∏ fᵢ) → ∏ sign(fᵢ)` | always | `signMultiply` |
//! | `sign((-1)^w) → (-1)^w` | `w` real (on the unit circle) | `signMinusOnePower` |
//! | `sign(sign z) → sign z` | always | `signIdempotent` |
//! | `sign(s) → -sign(-s)` | sum `s` leading with a negative term | `signNegate` |

use verin_arithmetic::Rational;
use verin_kernel::{
    BuiltinFunction, Construction, Error, FactBits, Integer, NodeView, RuleOutcome,
};

use super::definedness::require_defined;
use super::gaussian;
use super::negation::negated_sum;
use super::{Component, build, part_of};
use crate::angles::leaf;
use crate::constants::imaginary;
use crate::facts::{eligible, real};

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
        return Ok(RuleOutcome::Keep);
    }
    if real(&facts) {
        let bits = facts.bits;
        let known = if bits.contains(FactBits::POSITIVE) {
            Some((1, "Verin.Rules.signPositive"))
        } else if bits.contains(FactBits::NEGATIVE) {
            Some((-1, "Verin.Rules.signNegative"))
        } else if bits.contains(FactBits::ZERO) {
            Some((0, "Verin.Rules.signZero"))
        } else {
            None
        };
        if let Some((value, theorem)) = known
            && require_defined(construction, argument)?
        {
            construction.cite(theorem);
            return Ok(RuleOutcome::Replace(ctx.integer(Integer::from_i64(value))?));
        }
    }
    if let Some(value) = gaussian::read(ctx, argument)? {
        construction.cite("Verin.Rules.signGaussian");
        let run = ctx.run();
        let square = value
            .real
            .multiply(&value.real, run)?
            .add(&value.imaginary.multiply(&value.imaginary, run)?, run)?;
        let exponent = Rational::new(Integer::from_i64(-1), Integer::from_i64(2), run)?;
        let inverse = ctx.power(leaf(ctx, &square)?, ctx.rational(exponent)?)?;
        let real_term = ctx.multiply(leaf(ctx, &value.real)?, inverse)?;
        let imaginary_term = ctx.construct_builtin(
            BuiltinFunction::Multiply,
            &[leaf(ctx, &value.imaginary)?, inverse, imaginary(ctx)?],
        )?;
        return Ok(RuleOutcome::Replace(ctx.add(real_term, imaginary_term)?));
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
            factors.push(build(ctx, Component::Sign, factor)?);
        }
        construction.cite("Verin.Rules.signMultiply");
        return Ok(RuleOutcome::Replace(
            ctx.construct_builtin(BuiltinFunction::Multiply, &factors)?,
        ));
    }
    if function == BuiltinFunction::Power.id() {
        let [base, exponent] = arguments else {
            return Ok(RuleOutcome::Keep);
        };
        let minus_one = matches!(ctx.view(*base)?, NodeView::Integer(n) if n.to_i64() == Some(-1));
        if minus_one && real(&*ctx.facts(*exponent)?) {
            construction.cite("Verin.Rules.signMinusOnePower");
            return Ok(RuleOutcome::Replace(argument));
        }
        return Ok(RuleOutcome::Keep);
    }
    if function == BuiltinFunction::Add.id() {
        if let Some(negated) = negated_sum(ctx, argument)? {
            construction.cite("Verin.Rules.signNegate");
            let inner = build(ctx, Component::Sign, negated)?;
            let minus_one = ctx.integer(Integer::from_i64(-1))?;
            return Ok(RuleOutcome::Replace(ctx.multiply(minus_one, inner)?));
        }
        return Ok(RuleOutcome::Keep);
    }
    if part_of(ctx, function) == Some(Component::Sign) {
        construction.cite("Verin.Rules.signIdempotent");
        return Ok(RuleOutcome::Replace(argument));
    }
    Ok(RuleOutcome::Keep)
}
