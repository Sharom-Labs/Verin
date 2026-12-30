//! `conjugate`, the complex conjugate (Mathlib's `starRingEnd ℂ`). It is
//! pushed inward through everything it commutes with, so the canonical
//! form has `conjugate` only around symbols and calls it cannot enter.
//!
//! | Input → result | Evidence | Lean |
//! |---|---|---|
//! | `conjugate t → t` | `t` real | `conjugateReal` |
//! | `conjugate(a + bⅈ) → a - bⅈ` | exact rationals | `conjugateGaussian` |
//! | `conjugate(Σ tᵢ) → Σ conjugate(tᵢ)`, same for `∏` | always | `conjugateAdd`, `conjugateMultiply` |
//! | `conjugate(b^n) → conjugate(b)^n` | `n` integer | `conjugateIntegerPower` |
//! | `conjugate((-1)^f) → (-1)^(-f)` | `f` real | `conjugateMinusOnePower` |
//! | `conjugate(f(z)) → f(conjugate z)` | `f` is `exp`, `sin`, `cos`, `tan` | `conjugateExp`, `conjugateSin`, `conjugateCos`, `conjugateTan` |
//! | `conjugate(conjugate z) → z` | always | `conjugateInvolutive` |
//!
//! Not `log` or non-integer powers of other bases: they differ on the
//! negative real axis (`Verin.MustFail.conjugateLogOnCut`,
//! `conjugatePowerOnCut`).

use verin_kernel::{BuiltinFunction, Construction, Error, Expr, Integer, NodeView, RuleOutcome};

use super::gaussian;
use super::{Component, build, part_of};
use crate::facts::{eligible, integral, real};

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
        construction.cite("Verin.Rules.conjugateReal");
        return Ok(RuleOutcome::Replace(argument));
    }
    if let Some(value) = gaussian::read(ctx, argument)? {
        construction.cite("Verin.Rules.conjugateGaussian");
        return Ok(RuleOutcome::Replace(gaussian::build(
            ctx,
            &value.real,
            &value.imaginary.negate(),
        )?));
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(argument)?
    else {
        return Ok(RuleOutcome::Keep);
    };
    let is = |builtin: BuiltinFunction| function == builtin.id();
    let distributes = if is(BuiltinFunction::Add) {
        Some((BuiltinFunction::Add, "Verin.Rules.conjugateAdd"))
    } else if is(BuiltinFunction::Multiply) {
        Some((BuiltinFunction::Multiply, "Verin.Rules.conjugateMultiply"))
    } else if is(BuiltinFunction::Exp) {
        Some((BuiltinFunction::Exp, "Verin.Rules.conjugateExp"))
    } else if is(BuiltinFunction::Sin) {
        Some((BuiltinFunction::Sin, "Verin.Rules.conjugateSin"))
    } else if is(BuiltinFunction::Cos) {
        Some((BuiltinFunction::Cos, "Verin.Rules.conjugateCos"))
    } else if is(BuiltinFunction::Tan) {
        Some((BuiltinFunction::Tan, "Verin.Rules.conjugateTan"))
    } else {
        None
    };
    if let Some((outer, theorem)) = distributes {
        let mut inner = Vec::with_capacity(arguments.len());
        for &term in arguments {
            if !eligible(&*ctx.facts(term)?) {
                return Ok(RuleOutcome::Keep);
            }
            inner.push(build(ctx, Component::Conjugate, term)?);
        }
        construction.cite(theorem);
        return Ok(mirrored(ctx.construct_builtin(outer, &inner)?));
    }
    if is(BuiltinFunction::Power) {
        let [base, exponent] = arguments else {
            return Ok(RuleOutcome::Keep);
        };
        let exponent_facts = ctx.facts(*exponent)?;
        if integral(&exponent_facts) && eligible(&*ctx.facts(*base)?) {
            construction.cite("Verin.Rules.conjugateIntegerPower");
            let conjugated = build(ctx, Component::Conjugate, *base)?;
            return Ok(mirrored(ctx.power(conjugated, *exponent)?));
        }
        let minus_one = matches!(ctx.view(*base)?, NodeView::Integer(n) if n.to_i64() == Some(-1));
        if minus_one && real(&exponent_facts) {
            construction.cite("Verin.Rules.conjugateMinusOnePower");
            let negated = ctx.multiply(ctx.integer(Integer::from_i64(-1))?, *exponent)?;
            return Ok(mirrored(ctx.power(*base, negated)?));
        }
        return Ok(RuleOutcome::Keep);
    }
    if part_of(ctx, function) == Some(Component::Conjugate) {
        construction.cite("Verin.Rules.conjugateInvolutive");
        return Ok(RuleOutcome::Replace(arguments[0]));
    }
    Ok(RuleOutcome::Keep)
}

/// Nothing is dropped: the conjugate of each part is defined exactly where
/// the part is (`tan(conjugate z)` where `tan z` is), and constructing the
/// outcome keeps what cancels in it.
fn mirrored(outcome: Expr) -> RuleOutcome {
    RuleOutcome::ReplaceMatched(outcome)
}
