//! `atan` (for the argument of complex numbers): `atan m = π/2 - atan(1/m)`
//! for `|m| > 1`, then `atan x = atan(j/8) + atan v` with `j/8` the nearest
//! eighth to `x` in `[0, 1]` and `v = (x - j/8) / (1 + x j/8)`,
//! `|v| <= 1/16`, from the cached `atan(j/8)` and a short alternating series
//! in fixed point.
//!
//! The series is evaluated at the midpoint; `atan` has slope at most one,
//! so the radius of the argument is added to the result's.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer};
use verin_execution::Run;

use super::balls::{GUARD, relative_bits, widen};
use super::constants::{CONSTANT_ERROR, inverse_tangent_of_eighth, pi};
use super::fixed::{
    Result, bits, from_dyadic, power_of_two, quotient, shift_left, shift_right, to_ball,
};
use super::limbs::{Magnitude, SignedSum, length_for};

/// The ball of `atan` over the ball `t`.
pub(crate) fn inverse_tangent(t: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    let m = t.midpoint();
    if m.is_zero() {
        // |atan x| <= |x|.
        return Ball::new(Dyadic::ZERO, t.radius());
    }
    // Bound shifts before computing the binary order or allocating limbs.
    let exponent = t.radius().exponent();
    #[allow(clippy::manual_range_contains)] // Keep range traits out of extraction.
    if m.exponent() > 1048576 || exponent < -4194304 || exponent > 4194304 {
        return Err(ArithmeticError::NotDetermined);
    }
    let scale = working_scale(m, precision);
    #[allow(clippy::manual_range_contains)] // Keep range traits out of extraction.
    if scale < 8 || scale > 1048576 {
        return Err(ArithmeticError::NotDetermined);
    }
    let (value, error) = point(m, scale, run)?;
    widen(to_ball(value, error, -(scale as i64))?, t.radius())
}

fn working_scale(m: &Dyadic, precision: u64) -> u64 {
    precision
        .saturating_add(if precision <= 512 { 14 } else { GUARD })
        .saturating_add(relative_bits(m, precision.min(1048576)))
}

/// `atan m` at `scale` for a nonzero dyadic `m`, with its error in units.
///
/// `A = |m|` truncated is within one unit (slope at most one). For `A`
/// above one, `X = ⌊2^(2w) / A⌋` is within one unit of `1 / A` (at
/// `A 2^-w > 1`, `1/a` has slope below one, so that is within two units
/// of `1/|m|`), and `π/2` (π at scale `w - 1`) adds 3.
fn point(m: &Dyadic, scale: u64, run: &Run) -> Result<(Integer, u64)> {
    let unit = power_of_two(scale);
    let magnitude = from_dyadic(&m.abs(), scale);
    let (value, error) = if magnitude > unit {
        let inverse = quotient(&unit, &magnitude, scale, run)?;
        let (angle, error) = reduced(&inverse, scale, run)?;
        let half_pi = pi(scale - 1, run)?;
        (half_pi.subtract(&angle), error + 2 + CONSTANT_ERROR)
    } else {
        let (angle, error) = reduced(&magnitude, scale, run)?;
        (angle, error + 1)
    };
    Ok(if m.is_negative() {
        (value.negate(), error)
    } else {
        (value, error)
    })
}

/// `atan x` at the exact point `x = X 2^-w` in `[0, 1]`, with its error in
/// units.
///
/// `j = ⌊8x + 1/2⌋` makes `|8x - j| <= 1/2`, so `v = (8x - j)/(8 + jx)` has
/// `|v| <= 1/16`, and `atan x = atan(j/8) + atan v` (both nonnegative, so
/// the addition formula holds). `V = ⌊(8X - j 2^w) 2^w / (8 2^w + jX)⌋` is
/// within one unit of `v` (slope one: one unit of `atan v`). The powers
/// `P_0 = V`, `P_(i+1) = ⌊P_i V2 / 2^w⌋` with `V2 = ⌊V² / 2^w⌋` are within
/// `e_(i+1) <= v² e_i + 2 <= e_i / 200 + 2 < 3` units, the terms
/// `⌊P_i / (2i+1)⌋` within 4, and the alternating tail is below the first
/// omitted term `|v|^(2n+1) < 2^-σ(2n+1)`, one unit for `σ (2n+1) >= w`.
/// `atan(j/8)` adds 3.
fn reduced(x: &Integer, scale: u64, run: &Run) -> Result<(Integer, u64)> {
    let half = power_of_two(scale - 1);
    let j = shift_right(&shift_left(x, 3).add(&half), scale)
        .to_i64()
        .ok_or(ArithmeticError::NotDetermined)?;
    #[allow(clippy::manual_range_contains)] // Keep range traits out of extraction.
    if j < 0 || j > 8 {
        return Err(ArithmeticError::NotDetermined);
    }
    let j = j as u64;
    let unit = power_of_two(scale);
    let small = Integer::from_u64(j);
    let numerator = shift_left(x, 3).subtract(&unit.multiply(&small, run)?);
    let denominator = shift_left(&unit, 3).add(&x.multiply(&small, run)?);
    let v = quotient(&numerator, &denominator, scale, run)?;
    let (series, series_error) = alternating(&v, scale, run)?;
    let (base, base_error) = match j {
        0 => (Integer::ZERO, 0),
        // atan 1 = π/4: π at scale w - 2.
        8 => (pi(scale - 2, run)?, CONSTANT_ERROR),
        _ => (inverse_tangent_of_eighth(j, scale, run)?, CONSTANT_ERROR),
    };
    Ok((base.add(&series), series_error + 1 + base_error))
}

/// `Σ_(i<n) (-1)^i v^(2i+1) / (2i+1)` at the exact point `V 2^-w`
/// (`|v| < 1/8`), with the tail: within `4n + 1` units of `atan v`.
fn alternating(v: &Integer, scale: u64, run: &Run) -> Result<(Integer, u64)> {
    if v.is_zero() {
        return Ok((Integer::ZERO, 0));
    }
    let size = scale - bits(v);
    let terms = (scale + size) / size / 2;
    // The term of index i has the sign (-1)^i times the sign of v.
    let limbs = length_for(scale);
    let power = Magnitude::of(v, limbs)?;
    let mut square = power.clone();
    let mut product = Vec::new();
    square.multiply_shift(&power, scale, &mut product)?;
    alternating_sum(power, &square, product, scale, terms, v.is_negative(), run)
}

fn alternating_sum(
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
    let mut sum = SignedSum::new(limbs);
    let mut i = 0;
    while i < terms {
        super::exponential::check(run)?;
        term.divide_from(&power, 2 * i + 1);
        sum.add(&term, (i % 2 == 1) != negative)?;
        power.multiply_shift(square, scale, &mut product)?;
        i += 1;
    }
    let sum = sum.to_integer();
    Ok((sum, 4 * terms + 1))
}
