//! Fixed-point arithmetic for the series: an [`Integer`] `v` at scale `w`
//! stands for `v · 2^-w`. Every operation here truncates once, so its
//! result is within one unit (`2^-w`) of the exact result; the callers
//! count those units into a rigorous error bound and turn value and bound
//! into a [`Ball`] only at the end. This is much cheaper than ball
//! arithmetic per term (one integer operation instead of several rounded
//! dyadic ones), and the error analysis lives next to each series.

use std::borrow::Cow;

use cedar_arithmetic::{ArithmeticError, Ball, Dyadic, Integer};
use cedar_execution::Run;

pub(crate) type Result<T> = std::result::Result<T, ArithmeticError>;

/// `value · 2^bits`, exactly.
pub(crate) fn shift_left(value: &Integer, bits: u64) -> Integer {
    if value.is_zero() || bits == 0 {
        return value.clone();
    }
    let limbs = value.magnitude_limbs();
    let whole = (bits / 64) as usize;
    let part = bits % 64;
    let mut shifted = vec![0u64; whole];
    shifted.reserve(limbs.len() + 1);
    let mut carry = 0u64;
    for &limb in limbs.iter() {
        if part == 0 {
            shifted.push(limb);
        } else {
            shifted.push((limb << part) | carry);
            carry = limb >> (64 - part);
        }
    }
    if carry != 0 {
        shifted.push(carry);
    }
    Integer::from_sign_and_limbs(value.is_negative(), shifted)
}

/// `value · 2^-bits` truncated toward zero: within one unit of the exact
/// quotient, and never larger in magnitude.
pub(crate) fn shift_right(value: &Integer, bits: u64) -> Integer {
    if bits == 0 {
        return value.clone();
    }
    if bits >= value.bit_length() {
        return Integer::ZERO;
    }
    let limbs: Cow<'_, [u64]> = value.magnitude_limbs();
    let whole = (bits / 64) as usize;
    let part = bits % 64;
    let mut shifted = Vec::with_capacity(limbs.len() - whole);
    for index in whole..limbs.len() {
        let low = limbs[index];
        if part == 0 {
            shifted.push(low);
        } else {
            let high = limbs.get(index + 1).copied().unwrap_or(0);
            shifted.push((low >> part) | (high << (64 - part)));
        }
    }
    Integer::from_sign_and_limbs(value.is_negative(), shifted)
}

/// `2^bits` as an integer: one at scale `bits`.
pub(crate) fn power_of_two(bits: u64) -> Integer {
    shift_left(&Integer::ONE, bits)
}

/// The dyadic at scale `scale`, truncated toward zero: within one unit, and
/// exact when the dyadic has no bits below `2^-scale`.
pub(crate) fn from_dyadic(value: &Dyadic, scale: u64) -> Integer {
    let shift = value.exponent() as i128 + scale as i128;
    if shift >= 0 {
        shift_left(value.mantissa(), shift as u64)
    } else {
        shift_right(value.mantissa(), shift.unsigned_abs() as u64)
    }
}

/// `left · right` at scale `scale` (both at that scale): within one unit.
pub(crate) fn multiply(left: &Integer, right: &Integer, scale: u64, run: &Run) -> Result<Integer> {
    Ok(shift_right(&left.multiply(right, run)?, scale))
}

/// `value / divisor` for a positive divisor, rounded toward negative
/// infinity: within one unit.
pub(crate) fn divide(value: &Integer, divisor: u64, run: &Run) -> Result<Integer> {
    Ok(value.divide_floor(&Integer::from_u64(divisor), run)?.0)
}

/// `numerator / denominator` at scale `scale` (both at any common scale),
/// rounded toward negative infinity: within one unit.
pub(crate) fn quotient(
    numerator: &Integer,
    denominator: &Integer,
    scale: u64,
    run: &Run,
) -> Result<Integer> {
    Ok(shift_left(numerator, scale)
        .divide_floor(denominator, run)?
        .0)
}

/// Bits needed for `|value|`: `|value| < 2^bits`.
pub(crate) fn bits(value: &Integer) -> u64 {
    value.bit_length()
}

/// The ball `(value ± error) · 2^exponent`.
pub(crate) fn to_ball(value: Integer, error: u64, exponent: i64) -> Result<Ball> {
    let midpoint = Dyadic::from_parts(value, exponent)?;
    let radius = Dyadic::from_parts(Integer::from_u64(error), exponent)?;
    Ball::new(midpoint, &radius)
}

/// Sums error counts (in units), failing rather than wrapping.
pub(crate) fn total(errors: &[u64]) -> Result<u64> {
    errors.iter().try_fold(0u64, |sum, &error| {
        sum.checked_add(error).ok_or(ArithmeticError::NotDetermined)
    })
}

/// `left · right` for error counts, failing rather than wrapping.
pub(crate) fn times(left: u64, right: u64) -> Result<u64> {
    left.checked_mul(right)
        .ok_or(ArithmeticError::NotDetermined)
}

/// The smallest `n >= 1` with `|t|^n / n! < 2^-target` for `|t| < 2^-size`
/// (`size >= 0`): `n · size + Σ_(j<=n) ⌊log2 j⌋ >= target` suffices, the
/// sum being a lower bound of `log2(n!)`.
pub(crate) fn taylor_length(size: u64, target: u64) -> u64 {
    let mut length = 1u64;
    let mut factorial = 0u64;
    loop {
        if length * size + factorial >= target {
            return length;
        }
        length += 1;
        factorial += u64::from(63 - length.leading_zeros());
    }
}

/// The dyadic as a double, for choosing reduction integers only (never for
/// a bound): within a relative `2^-52`, or zero when far below `2^-1000`.
pub(crate) fn approximate(value: &Dyadic) -> f64 {
    let length = value.mantissa().bit_length();
    let drop = length.saturating_sub(60);
    let top = shift_right(value.mantissa(), drop);
    let exponent = value.exponent() as i128 + drop as i128;
    let leading = top.to_i64().unwrap_or(0) as f64;
    if exponent < -1100 {
        return 0.0;
    }
    leading * 2f64.powi(exponent.min(1100) as i32)
}
