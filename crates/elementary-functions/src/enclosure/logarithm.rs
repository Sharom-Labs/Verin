//! `log` of positive reals: `m = 2^k y` with `y` in `[3/4, 3/2)`, then
//! `log y = 2 atanh z` with `z = (y - 1)/(y + 1)`, `|z| <= 1/5`, summed in
//! fixed point, plus `k log 2` from the cached constant.
//!
//! The series is evaluated at the midpoint; the radius `r` of the argument
//! enters at the end through `|log x - log m| <= r / (m - r)` (the
//! derivative `1/ξ` is largest at the lower end).

use std::cmp::Ordering;

use cedar_arithmetic::{ArithmeticError, Ball, Dyadic, Integer, Rounding};
use cedar_execution::Run;

use super::balls::{GUARD, exact, relative_bits, widen, zero};
use super::constants::{log_term, logarithm_of_two};
use super::fixed::{Result, bits, from_dyadic, power_of_two, quotient, to_ball};
use super::limbs::{Magnitude, length_for};

/// The ball of `log` over a ball of positive reals; a ball reaching zero or
/// below cannot be decided.
pub(crate) fn logarithm(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    if !matches!(x.compare(&zero()), Some(Ordering::Greater)) {
        return Err(ArithmeticError::NotDetermined);
    }
    if exact_one(x) {
        return Ok(exact(Dyadic::ZERO));
    }
    let m = x.midpoint();
    let (value, error, scale) = point(m, precision, run)?;
    let centre = to_ball(value, error, -(scale as i64))?;
    let radius = x.radius();
    if radius.is_zero() {
        return Ok(centre);
    }
    // Positive: the ball lies above zero.
    let lowest = m.subtract(radius)?;
    let (spread, _) = radius.divide_rounded(&lowest, 30, Rounding::TowardPositiveInfinity, run)?;
    widen(centre, &spread)
}

fn exact_one(x: &Ball) -> bool {
    x.is_exact() && matches!(x.midpoint().cmp(&Dyadic::ONE), Ordering::Equal)
}

/// `atanh` at the exact point `Z 2^-scale` (`|Z| 2^-scale < 1/4`), times
/// two, and its error bound in units.
///
/// `Z2 = ⌊Z² / 2^w⌋` is within one unit of `z²`; the powers `P_0 = Z`,
/// `P_(j+1) = ⌊P_j Z2 / 2^w⌋` are within `e_(j+1) <= z² e_j + |z|^(2j+1) +
/// 1 <= e_j / 16 + 2`, so within 3 units, and the terms `⌊P_j / (2j+1)⌋`
/// within 4. The tail `Σ_(j>=n) |z|^(2j+1)/(2j+1) <= |z|^(2n+1) / (1 - z²)
/// <= 2 |z|^(2n+1)` is below one unit when `|z| < 2^-σ` and `σ (2n+1) >=
/// w + 1`. So `atanh` is within `4n + 1` units, twice it within `8n + 2`.
fn twice_inverse_hyperbolic_tangent(z: &Integer, scale: u64, run: &Run) -> Result<(Integer, u64)> {
    if z.is_zero() {
        return Ok((Integer::ZERO, 0));
    }
    let size = scale - bits(z);
    let terms = (scale + size) / size / 2;
    // Every term z^(2j+1) / (2j+1) has the sign of z: sum magnitudes.
    let limbs = length_for(scale);
    let power = Magnitude::of(z, limbs)?;
    let mut square = Magnitude::of(z, limbs)?;
    let mut product = Vec::new();
    square.multiply_shift(&power, scale, &mut product)?;
    atanh_sum(power, &square, product, scale, terms, z.is_negative(), run)
}

fn atanh_sum(
    mut power: Magnitude,
    square: &Magnitude,
    mut product: Vec<u64>,
    scale: u64,
    terms: u64,
    negative: bool,
    run: &Run,
) -> Result<(Integer, u64)> {
    let limbs = length_for(scale);
    let mut term = Magnitude::zero(limbs);
    let mut magnitude = Magnitude::zero(limbs);
    let mut j = 0;
    while j < terms {
        log_term(&mut magnitude, &mut term, &power, j, run)?;
        power.multiply_shift(square, scale, &mut product)?;
        j += 1;
    }
    let sum = magnitude.to_integer(negative);
    Ok((sum.add(&sum), 8 * terms + 2))
}

/// `log m` for a dyadic `m > 0`, as `(value, error, scale)`: within `error`
/// units of `2^-scale`.
///
/// With `Y` the reduced `y` truncated (within one unit), the exact point
/// `y' = Y 2^-w >= 3/4 - 2^-w > 0.7` has `|log y - log y'| <= 1/0.7 < 2`
/// units. `Z = ⌊(Y - 2^w) 2^w / (Y + 2^w)⌋` is within one unit of
/// `z' = (y' - 1)/(y' + 1)`, `|z'| <= 1/5`, and `log y' = 2 atanh z'`;
/// `2 atanh` has slope `2 / (1 - z²) < 2.1` there, so evaluating it at
/// `Z 2^-w` instead adds 3 units. `k log 2` adds `3|k|`.
fn point(m: &Dyadic, precision: u64, run: &Run) -> Result<(Integer, u64, u64)> {
    let (y, k) = normalize(m)?;
    let scale = working_scale(&y, k, precision)?;
    // Explicit comparisons keep RangeInclusive out of the extracted core.
    #[allow(clippy::manual_range_contains)]
    if scale < 8 || scale > 1048576 {
        return Err(ArithmeticError::NotDetermined);
    }
    let z = transform(&y, scale, run)?;
    let (value, series_error) = twice_inverse_hyperbolic_tangent(&z, scale, run)?;
    finish(value, series_error, k, scale, run)
}

fn normalize(m: &Dyadic) -> Result<(Dyadic, i64)> {
    let mut k = m
        .exponent()
        .checked_add(m.mantissa().bit_length() as i64)
        .ok_or(ArithmeticError::NotDetermined)?;
    let mut y = m.multiply_by_power_of_two(-k)?;
    if y < Dyadic::from_parts(Integer::from_i64(3), -2)? {
        y = y.multiply_by_power_of_two(1)?;
        k -= 1;
    }
    Ok((y, k))
}

fn working_scale(y: &Dyadic, k: i64, precision: u64) -> Result<u64> {
    // Near 1, log y ≈ y - 1: extra bits keep the result relatively accurate.
    let extra = if k == 0 {
        relative_bits(&y.subtract(&Dyadic::ONE)?, precision)
    } else {
        0
    };
    let k_bits = u64::from(64 - k.unsigned_abs().leading_zeros());
    let scale = precision + GUARD + k_bits + extra;
    Ok(scale)
}

fn transform(y: &Dyadic, scale: u64, run: &Run) -> Result<Integer> {
    let unit = power_of_two(scale);
    let reduced = from_dyadic(y, scale);
    quotient(&reduced.subtract(&unit), &reduced.add(&unit), scale, run)
}

fn finish(
    value: Integer,
    series_error: u64,
    k: i64,
    scale: u64,
    run: &Run,
) -> Result<(Integer, u64, u64)> {
    let error = series_error as u128 + 4 + super::exponential::reduction_error(k);
    if error > u64::MAX as u128 {
        return Err(ArithmeticError::NotDetermined);
    }
    let value = if k != 0 {
        let logarithm = logarithm_of_two(scale, run)?;
        value.add(&logarithm.multiply(&Integer::from_i64(k), run)?)
    } else {
        value
    };
    Ok((value, error as u64, scale))
}
