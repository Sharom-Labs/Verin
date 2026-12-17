//! `exp`: `x = k log 2 + t` with `|t| < 1/2`, a Taylor series for
//! `exp(t / 2^s)` in fixed point, `s` squarings, and the exact scaling by
//! `2^k`. The result is relative: `2^-precision` of the value.
//!
//! The series is evaluated at a point of the midpoint; the radius of the
//! argument enters at the end through `|exp(m ± r) - exp(m)| <= exp(m)
//! (e^r - 1)`.

use cedar_arithmetic::{ArithmeticError, Ball, Dyadic, Integer};
use cedar_execution::Run;

use super::balls::{GUARD, hull, one, top, widen};
use super::constants::{CONSTANT_ERROR, logarithm_of_two};
use super::fixed::{
    Result, approximate, bits, from_dyadic, power_of_two, taylor_length, times, to_ball, total,
};
use super::limbs::{Magnitude, SignedSum, length_for};

/// `exp m` as `(value ± error) · 2^exponent`.
pub(crate) struct Point {
    pub(crate) value: Integer,
    pub(crate) error: u64,
    pub(crate) exponent: i64,
}

/// The ball of `exp` over the ball `x`.
pub(crate) fn exponential(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    if x.is_exact() && x.midpoint().is_zero() {
        return Ok(one());
    }
    let radius = x.radius();
    if *radius > Dyadic::power_of_two(-1) {
        // Wide: exp is increasing, so the ends of the argument give the ends
        // of the result.
        let low = point(&x.midpoint().subtract(radius)?, precision, run)?;
        let high = point(&x.midpoint().add(radius)?, precision, run)?;
        return hull(&low.to_ball()?, &high.to_ball()?);
    }
    let centre = point(x.midpoint(), precision, run)?;
    if radius.is_zero() {
        return centre.to_ball();
    }
    // For r <= 1: e^r - 1 = r + r² (1/2 + r/6 + ...) <= r + r² (e - 2) <= r + r².
    let growth = radius.add(&radius.multiply(radius, run)?)?;
    let largest = Dyadic::from_parts(
        centre.value.abs().add(&Integer::from_u64(centre.error)),
        centre.exponent,
    )?;
    let spread = largest.multiply(&growth, run)?;
    widen(centre.to_ball()?, &spread)
}

impl Point {
    pub(crate) fn to_ball(&self) -> Result<Ball> {
        to_ball(self.value.clone(), self.error, self.exponent)
    }
}

/// The number of halvings before the series: about `√w / 2`, which roughly
/// balances the squarings against the series terms they save.
fn halvings(scale: u64) -> u64 {
    scale.isqrt().div_ceil(2)
}

/// `k`, the nearest integer to `m / log 2` (or one off it), so that
/// `t = m - k log 2` has `|t| < 1/2`. From a double while that is accurate
/// enough (`|m| < 2^40` puts the double within `2^-12` of `m`, so `|t| <=
/// log 2 · (1/2 + 2^-11) < 0.35`), otherwise from the fixed-point values.
fn reduction_integer(
    m: &Dyadic,
    size: i64,
    scaled: &Integer,
    logarithm: &Integer,
    run: &Run,
) -> Result<i64> {
    if size <= 40 {
        return Ok((approximate(m) / std::f64::consts::LN_2).round() as i64);
    }
    // ⌊(2M + L) / 2L⌋, the nearest integer to M / L.
    let twice = logarithm.add(logarithm);
    let (k, _) = scaled
        .add(scaled)
        .add(logarithm)
        .divide_floor(&twice, run)?;
    k.to_i64().ok_or(ArithmeticError::NotDetermined)
}

/// `exp m` for a dyadic `m` with `|m| < 2^62`, within `2^-(precision + 8)`
/// relative.
///
/// Error analysis, in units of `2^-w` (`w` the working scale):
///
/// - `M` is `m` truncated (within 1) and `L` is `log 2` (within 3), so
///   `T = M - k L` is within `δ = 1 + 3|k|` of `t = m - k log 2`. The rest
///   computes `exp(t')` for the exact point `t' = T 2^-w`; at the end
///   `exp t = exp(t') exp(t - t')` with `|exp(d) - 1| <= 2|d|` for `|d| <= 1`
///   adds `e^t' · 2δ <= 4δ` units (`|t'| < 1/2`, `e^(1/2) < 2`).
/// - The series for `exp(u)`, `u = t' / 2^s`, sums `R_0 = 2^w`,
///   `R_j = ⌊⌊R_(j-1) T / 2^(w+s)⌋ / j⌋`: each `R_j` is within
///   `e_j <= (|u| e_(j-1) + 1)/j + 1 <= 2` units (induction, `|u| <= 1/2`).
///   With the tail `Σ_(j>N) |u|^j/j! <= 2 |u|^(N+1)/(N+1)!` below one unit,
///   the sum is within `2N + 1` units of `exp(u)`.
/// - Relative errors, in units of `2^-w`, then: `exp(u) >= e^(-1/2) > 0.6`,
///   so `ε_0 <= 2 (2N + 1)`. Each squaring `P ← ⌊P² / 2^w⌋` of a value
///   at least `0.6` maps `(1 + θ)` to `(1 + θ)² - τ` with `0 <= τ <
///   1/0.6 < 2` units: `ε ← 2ε + ⌈ε² / 2^w⌉ + 2`.
/// - The result `P_s` is within `ε_s exp(t') <= 2 ε_s` units of `exp(t')`.
pub(crate) fn point(m: &Dyadic, precision: u64, run: &Run) -> Result<Point> {
    if m.is_zero() {
        return Ok(Point {
            value: Integer::ONE,
            error: 0,
            exponent: 0,
        });
    }
    let size = top(m);
    if size > 62 {
        return Err(ArithmeticError::NotDetermined);
    }
    // |k| <= |m| / log 2 + 1 < 2^(size + 1) + 1.
    let k_bits = (size.max(0) + 2) as u64;
    let halvings_guess = halvings(precision + GUARD);
    let scale = precision + GUARD + halvings_guess + k_bits;
    let s = halvings(scale);
    let scaled = from_dyadic(m, scale);
    let logarithm = logarithm_of_two(scale, run)?;
    let k = reduction_integer(m, size, &scaled, &logarithm, run)?;
    let reduced = scaled.subtract(&logarithm.multiply(&Integer::from_i64(k), run)?);
    if bits(&reduced) >= scale {
        // |t'| < 1/2 failed: cannot happen for the k above.
        return Err(ArithmeticError::NotDetermined);
    }
    let perturbation = total(&[1, times(CONSTANT_ERROR, k.unsigned_abs())?])?;

    // |u| < 2^-size_u with u = T 2^-(w+s).
    let size_u = scale + s - bits(&reduced);
    let terms = taylor_length(size_u, scale + 1) - 1;
    let limbs = length_for(scale);
    // Magnitudes |u|^j / j!, negative for odd j when u is.
    let argument = Magnitude::of(&reduced, limbs)?;
    let odd_negative = reduced.is_negative();
    let mut term = Magnitude::of(&power_of_two(scale), limbs)?;
    let mut series = SignedSum::new(limbs);
    series.add(&term, false)?;
    let mut product = Vec::new();
    for j in 1..=terms {
        run.check()?;
        term.multiply_shift(&argument, scale + s, &mut product)?;
        term.divide(j);
        series.add(&term, odd_negative && j % 2 == 1)?;
    }
    // Positive: within 2N + 1 units of exp(u) > 0.6 · 2^w.
    let mut sum = Magnitude::of(&series.to_integer(), limbs)?;
    let mut relative = times(2, total(&[times(2, terms)?, 1])?)?;
    for _ in 0..s {
        run.check()?;
        term.assign(&sum);
        sum.multiply_shift(&term, scale, &mut product)?;
        relative = total(&[times(2, relative)?, square_over(relative, scale), 2])?;
    }
    let sum = sum.to_integer(false);
    let error = total(&[times(2, relative)?, times(4, perturbation)?])?;
    let exponent = k
        .checked_sub_unsigned(scale)
        .ok_or(ArithmeticError::ExponentOutOfRange)?;
    Ok(Point {
        value: sum,
        error,
        exponent,
    })
}

/// `⌈ε² / 2^scale⌉`, for `ε < 2^60` (larger error counts are refused
/// earlier by [`total`] and [`times`] long before this matters).
fn square_over(error: u64, scale: u64) -> u64 {
    let square = u128::from(error) * u128::from(error);
    if square == 0 {
        0
    } else if scale >= 128 {
        1
    } else {
        ((square - 1) >> scale) as u64 + 1
    }
}

/// `E = exp 1`.
pub(crate) fn euler(precision: u64, run: &Run) -> Result<Ball> {
    point(&Dyadic::ONE, precision, run)?.to_ball()
}
