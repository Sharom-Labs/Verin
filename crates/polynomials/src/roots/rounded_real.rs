//! Wide real-root refinement. Rounded Newton steps propose an interval;
//! directed Horner evaluations certify its endpoint signs. Neither the
//! accuracy of the steps nor the reported convergence is a proof.

use verin_arithmetic::{Dyadic, Rounding};
use verin_execution::Run;

use super::RealInterval;
use crate::{IntegerPolynomial, PolynomialError};

const NEAR: Rounding = Rounding::Nearest;
const DOWN: Rounding = Rounding::TowardNegativeInfinity;
const UP: Rounding = Rounding::TowardPositiveInfinity;

pub(super) fn refine(
    p: &IntegerPolynomial,
    interval: &RealInterval,
    bits: u64,
    run: &Run,
) -> Result<Option<RealInterval>, PolynomialError> {
    let Ok(exponent) = i64::try_from(bits.saturating_add(4)) else {
        return Ok(None);
    };
    let (lo, _) = Dyadic::from_rational(&interval.lower, 64, DOWN, run)?;
    let (hi, _) = Dyadic::from_rational(&interval.upper, 64, UP, run)?;
    // Newton works in significant bits, while our target width is absolute.
    let top = |x: &Dyadic| i128::from(x.exponent()) + i128::from(x.mantissa().bit_length());
    let extra = top(&lo).max(top(&hi)).max(0) as u64;
    let Some(target) = bits.checked_add(extra).and_then(|b| b.checked_add(64)) else {
        return Ok(None);
    };
    let coefficients: Vec<_> = p.coefficients().iter().map(Dyadic::from_integer).collect();
    let tolerance = Dyadic::power_of_two(-exponent);
    let mut precision = 64;
    let mut point = lo
        .add(&hi)?
        .multiply_by_power_of_two(-1)?
        .round(precision, NEAR)?
        .0;
    for _ in 0..32 {
        run.check()?;
        let (value, slope) = value_and_slope(&coefficients, &point, precision, run)?;
        if slope.is_zero() {
            return Ok(None);
        }
        let step = value.divide_rounded(&slope, precision, NEAR, run)?.0;
        point = point.subtract_rounded(&step, precision, NEAR)?.0;
        if point < lo || hi < point {
            return Ok(None);
        }
        if precision == target && step.abs() <= tolerance {
            let radius = Dyadic::power_of_two(-exponent + 3);
            let lower = point.subtract(&radius)?;
            let upper = point.add(&radius)?;
            let a = lower.to_rational();
            let b = upper.to_rational();
            if a < interval.lower || interval.upper < b {
                return Ok(None);
            }
            let sign_a = sign(&coefficients, &lower, target, run)?;
            let sign_b = sign(&coefficients, &upper, target, run)?;
            let opposite = match (sign_a, sign_b) {
                (Some(a), Some(b)) => a != b,
                // Retain exact sign testing for cancellation too severe for
                // the inexpensive bounds, including rational endpoints.
                _ => p.sign_at(&a, run)? * p.sign_at(&b, run)? < 0,
            };
            return Ok(opposite.then_some(RealInterval { lower: a, upper: b }));
        }
        precision = precision.saturating_mul(2).min(target);
    }
    Ok(None)
}

fn value_and_slope(
    coefficients: &[Dyadic],
    x: &Dyadic,
    bits: u64,
    run: &Run,
) -> Result<(Dyadic, Dyadic), PolynomialError> {
    let mut coefficients = coefficients.iter().rev();
    let mut value = coefficients.next().cloned().unwrap_or(Dyadic::ZERO);
    let mut slope = Dyadic::ZERO;
    for coefficient in coefficients {
        run.check()?;
        let product = slope.multiply_rounded(x, bits, NEAR, run)?.0;
        slope = product.add_rounded(&value, bits, NEAR)?.0;
        let product = value.multiply_rounded(x, bits, NEAR, run)?.0;
        value = product.add_rounded(coefficient, bits, NEAR)?.0;
    }
    Ok((value, slope))
}

/// If the directed interval excludes zero, this is the exact sign. Sign
/// reversal for a negative multiplier swaps the old endpoints, not the
/// rounding directions of the new endpoints.
fn sign(
    coefficients: &[Dyadic],
    x: &Dyadic,
    bits: u64,
    run: &Run,
) -> Result<Option<i32>, PolynomialError> {
    let mut coefficients = coefficients.iter().rev();
    let mut lower = coefficients.next().cloned().unwrap_or(Dyadic::ZERO);
    let mut upper = lower.clone();
    for coefficient in coefficients {
        run.check()?;
        if x.is_negative() {
            std::mem::swap(&mut lower, &mut upper);
        }
        let product = lower.multiply_rounded(x, bits, DOWN, run)?.0;
        lower = product.add_rounded(coefficient, bits, DOWN)?.0;
        let product = upper.multiply_rounded(x, bits, UP, run)?.0;
        upper = product.add_rounded(coefficient, bits, UP)?.0;
    }
    Ok(if lower.signum() > 0 {
        Some(1)
    } else if upper.signum() < 0 {
        Some(-1)
    } else {
        None
    })
}
