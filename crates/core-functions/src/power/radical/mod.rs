//! Rational powers of positive rationals in canonical form, as in SymPy and
//! Mathematica: `12^(1/2) → 2·3^(1/2)`, `4^(1/4) → 2^(1/2)`,
//! `2^(3/2) → 2·2^(1/2)`, `2^(-1/2) → (1/2)·2^(1/2)`, and in products
//! `2^(1/2)·3^(1/2) → 6^(1/2)`. See [`canonical`] for the form.
//!
//! All rewrites hold on the principal branch for positive real bases
//! (`Verin.Rules.positiveProductPower`, `Verin.Rules.positiveInversePower`,
//! `Verin.Rules.positiveTower`, `Verin.Rules.positiveIntegerPart`).

mod atoms;
mod canonical;

use verin_arithmetic::Rational;
use verin_kernel::{BuiltinFunction, Construction, Ctx, Error, Expr, NodeView, RuleOutcome};

use crate::exact;
use canonical::{Canonical, canonical};

/// `value^exponent` for a positive rational `value` and a nonintegral
/// rational `exponent`.
#[cold]
#[inline(never)]
pub fn power(
    construction: &mut Construction<'_, '_>,
    value: Rational,
    exponent: Rational,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let radicals = [(value, exponent)];
    let Some(form) = canonical(ctx, exact::integer(1), &radicals)? else {
        return Ok(RuleOutcome::Keep);
    };
    let [(value, exponent)] = &radicals;
    if form.coefficient == exact::integer(1)
        && let [(base, power)] = form.powers.as_slice()
        && value.is_integer()
        && value.numerator() == base
        && power == exponent
    {
        return Ok(RuleOutcome::Keep);
    }
    cite(construction, &radicals);
    Ok(RuleOutcome::Replace(build(ctx, form)?))
}

/// `(c · ∏ rᵢ^eᵢ)^exponent` for a product of a positive rational and powers
/// of positive rationals with rational exponents, and a nonintegral
/// rational exponent: every factor is a positive real, so the power
/// distributes and the exponents multiply. `None` for any other product.
#[cold]
#[inline(never)]
pub fn distribute(
    construction: &mut Construction<'_, '_>,
    factors: &[Expr],
    exponent: &Rational,
) -> Result<Option<RuleOutcome>, Error> {
    let ctx = construction.ctx();
    let mut radicals = Vec::with_capacity(factors.len());
    for &factor in factors {
        let (base, inner) = match exact::number(ctx, factor)? {
            Some(number) => (number, exact::integer(1)),
            None => match radical(ctx, factor)? {
                Some(radical) => radical,
                None => return Ok(None),
            },
        };
        if base.signum() <= 0 {
            return Ok(None);
        }
        radicals.push((base, inner.multiply(exponent, ctx.run())?));
    }
    let Some(form) = canonical(ctx, exact::integer(1), &radicals)? else {
        return Ok(None);
    };
    construction.cite("Verin.Rules.positiveProductPower");
    construction.cite("Verin.Rules.positiveTower");
    cite(construction, &radicals);
    Ok(Some(RuleOutcome::Replace(build(ctx, form)?)))
}

/// `(base, exponent)` when `expression` is a power of a positive rational
/// with a rational exponent.
pub fn radical(ctx: &Ctx<'_>, expression: Expr) -> Result<Option<(Rational, Rational)>, Error> {
    let NodeView::Call {
        function,
        arguments: &[base, exponent],
    } = ctx.view(expression)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Power.id() {
        return Ok(None);
    }
    let (Some(base), Some(exponent)) = (exact::number(ctx, base)?, exact::number(ctx, exponent)?)
    else {
        return Ok(None);
    };
    Ok((base.signum() > 0).then_some((base, exponent)))
}

/// The product `coefficient · ∏ base^exponent` of the given radicals in
/// canonical form: the new coefficient and the powers, or `None` beyond
/// the budget.
pub fn product(
    construction: &mut Construction<'_, '_>,
    radicals: &[(Rational, Rational)],
) -> Result<Option<(Rational, Vec<Expr>)>, Error> {
    let ctx = construction.ctx();
    let Some(form) = canonical(ctx, exact::integer(1), radicals)? else {
        return Ok(None);
    };
    construction.cite("Verin.Rules.positiveProductPower");
    construction.cite("Verin.Rules.mergePowers");
    cite(construction, radicals);
    let mut powers = Vec::with_capacity(form.powers.len());
    for (base, exponent) in form.powers {
        powers.push(ctx.power(ctx.integer(base)?, ctx.rational(exponent)?)?);
    }
    Ok(Some((form.coefficient, powers)))
}

fn cite(construction: &Construction<'_, '_>, radicals: &[(Rational, Rational)]) {
    if !construction.recording() {
        return;
    }
    construction.cite("Verin.Rules.positiveProductPower");
    construction.cite("Verin.Rules.positiveTower");
    construction.cite("Verin.Rules.positiveIntegerPart");
    if radicals
        .iter()
        .any(|(base, exponent)| !base.is_integer() || exponent.signum() < 0)
    {
        construction.cite("Verin.Rules.positiveInversePower");
    }
}

fn build(ctx: &Ctx<'_>, form: Canonical) -> Result<Expr, Error> {
    let mut factors = Vec::with_capacity(form.powers.len() + 1);
    if form.coefficient != exact::integer(1) {
        factors.push(exact::leaf(ctx, form.coefficient)?);
    }
    for (base, exponent) in form.powers {
        factors.push(ctx.power(ctx.integer(base)?, ctx.rational(exponent)?)?);
    }
    match factors.as_slice() {
        [] => ctx.integer(verin_arithmetic::Integer::ONE),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(BuiltinFunction::Multiply, &factors),
    }
}
