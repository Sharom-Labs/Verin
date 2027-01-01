//! Existence of a limit by a bound.
//!
//! Let `uᵢ = xᵢ/λᵢ` and give `uᵢ` the weight `1/kᵢ`, `kᵢ` even. Suppose
//! that, with a sign `σ`, the denominator `σ·Q` has no term of weight below
//! 1 and that its part of weight 1 is at least `μ·N(u)` with `N(u) = Σ uᵢ^kᵢ`
//! and `μ > 0`. A monomial of weight `w` is at most `N(u)^w` in modulus, so
//! near 0 `|Q| ≥ μ/2·N(u)`, which is positive away from the point, and
//! every term of `P - L·Q` of weight above 1 is `o(Q)`. If all are, then
//! `|P/Q - L| ≤ C·N(u)^δ → 0`, with `δ` the least weight minus 1.
//!
//! The lower bound is by weighted arithmetic and geometric means: for
//! `Σ αᵢ/kᵢ = 1`, `|u^α| ≤ Σ (αᵢ/kᵢ)·uᵢ^kᵢ`. A mixed term with a positive
//! coefficient and even exponents is not negative and needs no bound.
//!
//! Mathlib has both steps, `Real.geom_mean_le_arith_mean_weighted` and
//! `tendsto_of_tendsto_of_tendsto_of_le_of_le'` (the squeeze theorem).

use verin_kernel::{Ctx, Rational};

use super::polynomial::{Fraction, Polynomial, Refusal, whole};

/// What [`check`] verifies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Squeeze {
    /// The even powers `kᵢ`.
    pub powers: Vec<u32>,
    /// The scales `λᵢ > 0`.
    pub scales: Vec<Rational>,
    /// `μ > 0`.
    pub margin: Rational,
    /// `δ > 0`; `None` when `P = L·Q`.
    pub order: Option<Rational>,
}

type PowersAndScales = (Vec<u32>, Vec<Rational>);

/// The even powers and scales that suit `denominator`.
pub(super) fn find(
    ctx: &Ctx<'_>,
    denominator: &Polynomial,
) -> Result<Option<PowersAndScales>, Refusal> {
    let count = denominator.count;
    let mut powers = Vec::with_capacity(count);
    let mut scales = Vec::with_capacity(count);
    for index in 0..count {
        // The lowest pure power of the variable.
        let pure = denominator
            .terms
            .iter()
            .filter(|(exponents, _)| {
                exponents
                    .iter()
                    .enumerate()
                    .all(|(other, e)| (other == index) == (*e > 0))
            })
            .min_by_key(|(exponents, _)| exponents[index]);
        let Some((exponents, value)) = pure else {
            return Ok(None);
        };
        let power = exponents[index];
        if power % 2 == 1 {
            return Ok(None);
        }
        powers.push(power);
        scales.push(balancing(ctx, &value.abs(), power)?);
    }
    Ok(Some((powers, scales)))
}

/// A rational `λ > 0` with `value·λ^power` near 1, by bisection.
fn balancing(ctx: &Ctx<'_>, value: &Rational, power: u32) -> Result<Rational, Refusal> {
    let run = ctx.run();
    let error = verin_kernel::Error::from;
    let above_one = |scale: &Rational| -> Result<bool, Refusal> {
        let raised = scale.power(i64::from(power), run).map_err(error)?;
        Ok(raised.multiply(value, run)? > Rational::ONE)
    };
    let half = whole(2).reciprocal().map_err(error)?;
    let (mut low, mut high) = (Rational::ONE, Rational::ONE);
    for _ in 0..64 {
        if above_one(&high)? {
            break;
        }
        high = high.multiply(&whole(2), run)?;
    }
    for _ in 0..64 {
        if !above_one(&low)? {
            break;
        }
        low = low.multiply(&half, run)?;
    }
    for _ in 0..12 {
        let middle = low.add(&high, run)?.multiply(&half, run)?;
        if above_one(&middle)? {
            high = middle;
        } else {
            low = middle;
        }
    }
    Ok(low)
}

/// The weight `Σ αᵢ/kᵢ`.
fn weight(ctx: &Ctx<'_>, exponents: &[u32], powers: &[u32]) -> Result<Rational, Refusal> {
    let mut total = Rational::ZERO;
    for (e, k) in exponents.iter().zip(powers) {
        let part = whole(i64::from(*e))
            .divide(&whole(i64::from(*k)), ctx.run())
            .map_err(verin_kernel::Error::from)?;
        total = total.add(&part, ctx.run())?;
    }
    Ok(total)
}

fn rescaled(
    ctx: &Ctx<'_>,
    polynomial: &Polynomial,
    scales: &[Rational],
) -> Result<Polynomial, Refusal> {
    let mut result = polynomial.clone();
    for (exponents, value) in &mut result.terms {
        for (e, scale) in exponents.iter().zip(scales) {
            let factor = scale
                .power(i64::from(*e), ctx.run())
                .map_err(verin_kernel::Error::from)?;
            *value = value.multiply(&factor, ctx.run())?;
        }
    }
    Ok(result)
}

/// The margin `μ` of `denominator` and its sign `σ`, if the bound holds.
pub(super) fn margin(
    ctx: &Ctx<'_>,
    denominator: &Polynomial,
    powers: &[u32],
    scales: &[Rational],
) -> Result<Option<(Rational, i32)>, Refusal> {
    if powers.len() != denominator.count
        || scales.len() != denominator.count
        || powers.iter().any(|k| *k == 0 || k % 2 == 1)
        || scales.iter().any(|scale| scale.signum() <= 0)
    {
        return Ok(None);
    }
    let run = ctx.run();
    let scaled = rescaled(ctx, denominator, scales)?;
    let pure = |index: usize| {
        let mut exponents = vec![0; powers.len()];
        exponents[index] = powers[index];
        scaled.terms.get(&exponents).cloned()
    };
    let Some(sign) = pure(0).map(|value| value.signum()) else {
        return Ok(None);
    };
    let sigma = whole(i64::from(sign));
    let mut margins = Vec::with_capacity(powers.len());
    for index in 0..powers.len() {
        let Some(value) = pure(index) else {
            return Ok(None);
        };
        margins.push(value.multiply(&sigma, run)?);
    }
    for (exponents, value) in &scaled.terms {
        let weight = weight(ctx, exponents, powers)?;
        if weight < Rational::ONE {
            return Ok(None);
        }
        let mixed = exponents.iter().filter(|e| **e > 0).count() > 1;
        if weight > Rational::ONE || !mixed {
            continue;
        }
        let even = exponents.iter().all(|e| e % 2 == 0);
        if even && value.signum() == sign {
            continue;
        }
        for (margin, (e, k)) in margins.iter_mut().zip(exponents.iter().zip(powers)) {
            let share = whole(i64::from(*e))
                .divide(&whole(i64::from(*k)), run)
                .map_err(verin_kernel::Error::from)?;
            *margin = margin.subtract(&value.abs().multiply(&share, run)?, run)?;
        }
    }
    let smallest = margins.into_iter().min().unwrap_or(Rational::ZERO);
    Ok((smallest.signum() > 0).then_some((smallest, sign)))
}

/// The least weight above 1 of `P - L·Q`, if all its weights are above 1:
/// `Some(None)` when it is zero.
pub(super) fn order(
    ctx: &Ctx<'_>,
    fraction: &Fraction,
    limit: &Rational,
    powers: &[u32],
) -> Result<Option<Option<Rational>>, Refusal> {
    let shifted = fraction
        .denominator
        .scale(&limit.negate(), ctx)?
        .add(&fraction.numerator, ctx)?;
    let mut least: Option<Rational> = None;
    for exponents in shifted.terms.keys() {
        let above = weight(ctx, exponents, powers)?.subtract(&Rational::ONE, ctx.run())?;
        if above.signum() <= 0 {
            return Ok(None);
        }
        least = Some(match least {
            Some(known) => known.min(above),
            None => above,
        });
    }
    Ok(Some(least))
}

/// Whether `squeeze` proves that `fraction` tends to `limit` at 0.
pub(super) fn check(
    ctx: &Ctx<'_>,
    fraction: &Fraction,
    limit: &Rational,
    squeeze: &Squeeze,
) -> Result<bool, Refusal> {
    let Some((found, _)) = margin(ctx, &fraction.denominator, &squeeze.powers, &squeeze.scales)?
    else {
        return Ok(false);
    };
    let Some(order) = order(ctx, fraction, limit, &squeeze.powers)? else {
        return Ok(false);
    };
    Ok(found == squeeze.margin && order == squeeze.order)
}
