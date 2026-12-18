//! `real_part` and `imaginary_part` (Mathlib's `Complex.re` and
//! `Complex.im`, as complex values). Both are real-linear, so they
//! distribute over sums and take real factors out of products: the
//! canonical form has them only around terms with no real factor, which
//! is unique and lets `x = real_part(x) + ⅈ·imaginary_part(x)` cancel
//! term by term.
//!
//! | Input → result | Evidence | Lean |
//! |---|---|---|
//! | `real_part t → t`, `imaginary_part t → 0` | `t` real (the latter keeps `t`'s definedness) | `realPartReal`, `imaginaryPartReal` |
//! | `real_part(a + bⅈ) → a`, `imaginary_part(a + bⅈ) → b` | exact rationals | `realPartGaussian`, `imaginaryPartGaussian` |
//! | `part(Σ tᵢ) → Σ part(tᵢ)` | always | `realPartAdd`, `imaginaryPartAdd` |
//! | `part(c·w) → c·part(w)` | `c` the product of the real factors | `realPartRealFactor`, `imaginaryPartRealFactor` |
//! | `real_part(ⅈ·w) → -imaginary_part(w)`, `imaginary_part(ⅈ·w) → real_part(w)` | one factor `ⅈ` | `realPartImaginaryFactor`, `imaginaryPartImaginaryFactor` |
//! | `real_part(conjugate z) → real_part z`, `imaginary_part(conjugate z) → -imaginary_part z` | always | `realPartConjugate`, `imaginaryPartConjugate` |
//!
//! Products of two non-real factors are kept: `real_part(z w)` is not
//! `real_part(z) real_part(w)` (`Verin.MustFail.realPartNotMultiplicative`).

use verin_kernel::{BuiltinFunction, Construction, Error, Expr, Integer, NodeView, RuleOutcome};

use super::definedness::require_defined;
use super::gaussian;
use super::{Component, build, part_of};
use crate::angles::leaf;
use crate::constants::is_imaginary_unit;
use crate::facts::{eligible, real};

pub(crate) fn construct_real(
    construction: &mut Construction<'_, '_>,
) -> Result<RuleOutcome, Error> {
    construct(construction, Component::RealPart)
}

pub(crate) fn construct_imaginary(
    construction: &mut Construction<'_, '_>,
) -> Result<RuleOutcome, Error> {
    construct(construction, Component::ImaginaryPart)
}

/// The theorem names of `part`: (real, Gaussian, sum, real factor,
/// imaginary factor, conjugate).
fn theorems(part: Component) -> [&'static str; 6] {
    if part == Component::RealPart {
        [
            "Verin.Rules.realPartReal",
            "Verin.Rules.realPartGaussian",
            "Verin.Rules.realPartAdd",
            "Verin.Rules.realPartRealFactor",
            "Verin.Rules.realPartImaginaryFactor",
            "Verin.Rules.realPartConjugate",
        ]
    } else {
        [
            "Verin.Rules.imaginaryPartReal",
            "Verin.Rules.imaginaryPartGaussian",
            "Verin.Rules.imaginaryPartAdd",
            "Verin.Rules.imaginaryPartRealFactor",
            "Verin.Rules.imaginaryPartImaginaryFactor",
            "Verin.Rules.imaginaryPartConjugate",
        ]
    }
}

fn construct(
    construction: &mut Construction<'_, '_>,
    part: Component,
) -> Result<RuleOutcome, Error> {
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
    let [
        real_theorem,
        gaussian_theorem,
        sum,
        real_factor,
        unit_factor,
        conjugate,
    ] = theorems(part);
    let is_real_part = part == Component::RealPart;
    if real(&facts) {
        if is_real_part {
            construction.cite(real_theorem);
            return Ok(RuleOutcome::Replace(argument));
        }
        if require_defined(construction, argument)? {
            construction.cite(real_theorem);
            return Ok(RuleOutcome::Replace(ctx.integer(Integer::ZERO)?));
        }
        return Ok(RuleOutcome::Keep);
    }
    if let Some(value) = gaussian::read(ctx, argument)? {
        construction.cite(gaussian_theorem);
        let component = if is_real_part {
            value.real
        } else {
            value.imaginary
        };
        return Ok(RuleOutcome::Replace(leaf(ctx, &component)?));
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(argument)?
    else {
        return Ok(RuleOutcome::Keep);
    };
    if function == BuiltinFunction::Add.id() {
        let mut terms = Vec::with_capacity(arguments.len());
        for &term in arguments {
            if !eligible(&*ctx.facts(term)?) {
                return Ok(RuleOutcome::Keep);
            }
            terms.push(build(ctx, part, term)?);
        }
        construction.cite(sum);
        return Ok(RuleOutcome::Replace(
            ctx.construct_builtin(BuiltinFunction::Add, &terms)?,
        ));
    }
    if function == BuiltinFunction::Multiply.id() {
        return product(construction, part, arguments, real_factor, unit_factor);
    }
    if part_of(ctx, function) == Some(Component::Conjugate) {
        construction.cite(conjugate);
        let inner = build(ctx, part, arguments[0])?;
        return Ok(RuleOutcome::Replace(if is_real_part {
            inner
        } else {
            ctx.multiply(ctx.integer(Integer::from_i64(-1))?, inner)?
        }));
    }
    Ok(RuleOutcome::Keep)
}

/// `part(c · ⅈ^k · w)` for the real factors `c` and at most one `ⅈ`.
fn product(
    construction: &mut Construction<'_, '_>,
    part: Component,
    factors: &[Expr],
    real_factor: &'static str,
    unit_factor: &'static str,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let mut reals = Vec::new();
    let mut rest = Vec::new();
    let mut units = 0;
    for &factor in factors {
        let facts = ctx.facts(factor)?;
        if !eligible(&facts) {
            return Ok(RuleOutcome::Keep);
        }
        if real(&facts) {
            reals.push(factor);
        } else if is_imaginary_unit(ctx, factor)? {
            units += 1;
        } else {
            rest.push(factor);
        }
    }
    if units > 1 || (reals.is_empty() && units == 0) {
        return Ok(RuleOutcome::Keep);
    }
    let inner = match rest.as_slice() {
        [] => ctx.integer(Integer::ONE)?,
        [only] => *only,
        _ => ctx.construct_builtin(BuiltinFunction::Multiply, &rest)?,
    };
    if !reals.is_empty() {
        construction.cite(real_factor);
    }
    let component = if units == 0 {
        build(ctx, part, inner)?
    } else {
        construction.cite(unit_factor);
        if part == Component::RealPart {
            let imaginary = build(ctx, Component::ImaginaryPart, inner)?;
            reals.push(ctx.integer(Integer::from_i64(-1))?);
            imaginary
        } else {
            build(ctx, Component::RealPart, inner)?
        }
    };
    reals.push(component);
    Ok(RuleOutcome::Replace(
        ctx.construct_builtin(BuiltinFunction::Multiply, &reals)?,
    ))
}
