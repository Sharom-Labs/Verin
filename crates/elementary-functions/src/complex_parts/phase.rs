//! `phase`, the principal argument (Mathlib's `Complex.arg`, in
//! `(-π, π]`), undefined at zero: Mathlib's `arg 0 = 0` is a junk value.
//! A kept call is only defined where its argument is nonzero, like
//! `log(x)`.
//!
//! | Input → result | Evidence | Lean |
//! |---|---|---|
//! | `phase 0` raises `Undefined` | argument proved zero | `rejectPhaseZero` |
//! | `phase t → 0`, `π` | `t` positive, negative real; keeps `t`'s definedness | `phasePositive`, `phaseNegative` |
//! | `phase(c·(-1)^f) → fπ`, `(f - 1)π` | exact rational `c > 0`, `c < 0`; rational `0 < f < 1` | `phaseMinusOnePower`, `phaseNegatedMinusOnePower` |
//! | `phase(a + bⅈ) → arctan(x=a, y=b)` | exact rationals `a`, `b ≠ 0` (`arctan_xy` then folds) | `phaseGaussian` |
//! | `phase(c·w) → phase(w)` | `c` the product of the positive real factors; keeps their definedness | `phasePositiveFactor` |

use verin_arithmetic::Rational;
use verin_kernel::{
    BuiltinFunction, Construction, Error, ErrorKind, Expr, FactBits, Integer, NodeView, RuleOutcome,
};

use super::definedness::require_defined;
use super::{Component, build, gaussian};
use crate::angles::leaf;
use crate::constants::pi;
use crate::facts::{eligible, number, real};
use crate::names::Named;

/// `f` for the canonical `(-1)^f`, `0 < f < 1`.
fn minus_one_exponent(e: Expr, ctx: &verin_kernel::Ctx<'_>) -> Result<Option<Rational>, Error> {
    let NodeView::Call {
        function,
        arguments: [base, exponent],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Power.id()
        || !matches!(ctx.view(*base)?, NodeView::Integer(n) if n.to_i64() == Some(-1))
    {
        return Ok(None);
    }
    Ok(number(ctx, *exponent)?.filter(|f| f.signum() > 0 && f.numerator() < f.denominator()))
}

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
    if facts.bits.contains(FactBits::ZERO) {
        construction.cite("Verin.Rules.rejectPhaseZero");
        return Err(Error::new(
            ErrorKind::Undefined { condition: None },
            "phase is undefined at zero",
        ));
    }
    if real(&facts) {
        if facts.bits.contains(FactBits::POSITIVE) && require_defined(construction, argument)? {
            construction.cite("Verin.Rules.phasePositive");
            return Ok(RuleOutcome::Replace(ctx.integer(Integer::ZERO)?));
        }
        if facts.bits.contains(FactBits::NEGATIVE) && require_defined(construction, argument)? {
            construction.cite("Verin.Rules.phaseNegative");
            return Ok(RuleOutcome::Replace(pi(ctx)?));
        }
        return Ok(RuleOutcome::Keep);
    }
    if let Some(f) = minus_one_exponent(argument, ctx)? {
        construction.cite("Verin.Rules.phaseMinusOnePower");
        return Ok(RuleOutcome::Replace(
            ctx.multiply(leaf(ctx, &f)?, pi(ctx)?)?,
        ));
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(argument)?
    else {
        return Ok(RuleOutcome::Keep);
    };
    if function == BuiltinFunction::Add.id()
        && let Some(value) = gaussian::read(ctx, argument)?
    {
        let Some(arctan_xy) = ctx.registry().function(Named::ArctanXY.name()) else {
            return Ok(RuleOutcome::Keep);
        };
        construction.cite("Verin.Rules.phaseGaussian");
        let b = leaf(ctx, &value.imaginary)?;
        let a = leaf(ctx, &value.real)?;
        return Ok(RuleOutcome::Replace(ctx.construct(arctan_xy, &[a, b])?));
    }
    if function != BuiltinFunction::Multiply.id() {
        return Ok(RuleOutcome::Keep);
    }
    // c·(-1)^f with an exact rational c.
    if let [coefficient, unit] = arguments
        && let (Some(c), Some(f)) = (number(ctx, *coefficient)?, minus_one_exponent(*unit, ctx)?)
    {
        let angle = if c.signum() > 0 {
            construction.cite("Verin.Rules.phaseMinusOnePower");
            f
        } else {
            construction.cite("Verin.Rules.phaseNegatedMinusOnePower");
            f.subtract(&Rational::ONE, ctx.run())?
        };
        return Ok(RuleOutcome::Replace(
            ctx.multiply(leaf(ctx, &angle)?, pi(ctx)?)?,
        ));
    }
    let mut rest = Vec::with_capacity(arguments.len());
    let mut dropped = Vec::new();
    for &factor in arguments {
        let facts = ctx.facts(factor)?;
        if real(&facts) && facts.bits.contains(FactBits::POSITIVE) {
            dropped.push(factor);
        } else {
            rest.push(factor);
        }
    }
    if dropped.is_empty() || rest.is_empty() {
        return Ok(RuleOutcome::Keep);
    }
    let dropped = match dropped.as_slice() {
        [only] => *only,
        _ => ctx.construct_builtin(BuiltinFunction::Multiply, &dropped)?,
    };
    if !require_defined(construction, dropped)? {
        return Ok(RuleOutcome::Keep);
    }
    construction.cite("Verin.Rules.phasePositiveFactor");
    let inner = match rest.as_slice() {
        [only] => *only,
        _ => ctx.construct_builtin(BuiltinFunction::Multiply, &rest)?,
    };
    Ok(RuleOutcome::Replace(build(ctx, Component::Phase, inner)?))
}
