//! `exp`: `x = k log 2 + t` with `|t| < 1/2`, a Taylor series for
//! `exp(t / 2^s)` in fixed point, `s` squarings, and the exact scaling by
//! `2^k`. The result is relative: `2^-precision` of the value.
//!
//! The series is evaluated at a point of the midpoint; the radius of the
//! argument enters at the end through `|exp(m ± r) - exp(m)| <= exp(m)
//! (e^r - 1)`.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer};
use verin_execution::Run;

use super::balls::{GUARD, hull, one, top, widen};
use super::constants::{CONSTANT_ERROR, logarithm_of_two};
use super::fixed::{Result, approximate, bits, from_dyadic, power_of_two, taylor_length, to_ball};
use super::limbs::{Magnitude, SignedSum, length_for};

/// `exp m` as `(value ± error) · 2^exponent`.
pub(crate) struct Point {
    pub(crate) value: Integer,
    pub(crate) error: u64,
    pub(crate) exponent: i64,
}

/// The ball of `exp` over the ball `x`.
pub(crate) fn exponential(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    if exact_zero(x) {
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

pub(super) fn exact_zero(x: &Ball) -> bool {
    x.is_exact() && x.midpoint().is_zero()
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
pub(super) fn reduction_integer(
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
    // Refuse before adding the mantissa length to a near-maximum exponent.
    if m.exponent() > 62 {
        return Err(ArithmeticError::NotDetermined);
    }
    let size = top(m);
    if size > 62 || precision > 1 << 20 {
        return Err(ArithmeticError::NotDetermined);
    }
    let (scale, s) = parameters(size, precision);
    // Reserve headroom for exact endpoint alignment, even at the maximum
    // public precision (100,000 bits plus guards).
    if scale > 1 << 20 || s > scale {
        return Err(ArithmeticError::NotDetermined);
    }
    let scaled = from_dyadic(m, scale);
    let logarithm = logarithm_of_two(scale, run)?;
    let k = reduction_integer(m, size, &scaled, &logarithm, run)?;
    let reduced = scaled.subtract(&logarithm.multiply(&Integer::from_i64(k), run)?);
    if bits(&reduced) >= scale {
        // |t'| < 1/2 failed: cannot happen for the k above.
        return Err(ArithmeticError::NotDetermined);
    }
    // Check both obligations independently of how k was proposed. Even a
    // poor approximation can only cause a refusal, never an unsound ball.
    let perturbation = reduction_error(k);
    if !within_unit(perturbation, scale) {
        return Err(ArithmeticError::NotDetermined);
    }
    let (sum, relative) = evaluate(&reduced, scale, s, run)?;
    finish(sum, relative, perturbation, k, scale)
}

fn within_unit(n: u128, scale: u64) -> bool {
    scale >= 128 || n <= (1u128 << scale)
}

pub(super) fn reduction_error(k: i64) -> u128 {
    let magnitude = if k < 0 {
        (-(k as i128)) as u128
    } else {
        k as u128
    };
    1 + CONSTANT_ERROR as u128 * magnitude
}

fn finish(sum: Integer, relative: u64, perturbation: u128, k: i64, scale: u64) -> Result<Point> {
    let bound = 2 * relative as u128 + 4 * perturbation;
    if bound > u64::MAX as u128 {
        return Err(ArithmeticError::NotDetermined);
    }
    let exponent = k as i128 - scale as i128;
    if exponent < i64::MIN as i128 {
        return Err(ArithmeticError::ExponentOutOfRange);
    }
    Ok(Point {
        value: sum,
        error: bound as u64,
        exponent: exponent as i64,
    })
}

/// Cost and accuracy heuristic. Inclusion does not depend on its choices.
pub(super) fn parameters(size: i64, precision: u64) -> (u64, u64) {
    // |k| <= |m| / log 2 + 1 < 2^(size + 1) + 1.
    let k_bits = (size.max(0) + 2) as u64;
    let halvings_guess = halvings(precision + GUARD);
    let scale = precision + GUARD + halvings_guess + k_bits;
    let s = halvings(scale);
    (scale, s)
}

fn evaluate(reduced: &Integer, scale: u64, s: u64, run: &Run) -> Result<(Integer, u64)> {
    let size_u = scale + s - bits(reduced);
    let terms = taylor_length(size_u, scale + 1) - 1;
    let limbs = length_for(scale);
    let argument = Magnitude::of(reduced, limbs)?;
    let term = Magnitude::of(&power_of_two(scale), limbs)?;
    let mut series = SignedSum::new(limbs);
    series.add(&term, false)?;
    let product = Vec::new();
    let negative = reduced.is_negative();
    let (series, term, product) = taylor(
        series,
        term,
        product,
        &argument,
        negative,
        scale + s,
        terms,
        run,
    )?;
    let sum = Magnitude::of(&series.to_integer(), limbs)?;
    square(sum, term, product, scale, s, 4 * terms + 2, run)
}

// Loop state is threaded through arguments so Aeneas extracts the loop.
#[allow(clippy::too_many_arguments)]
fn taylor(
    mut series: SignedSum,
    mut term: Magnitude,
    mut product: Vec<u64>,
    argument: &Magnitude,
    negative: bool,
    shift: u64,
    terms: u64,
    run: &Run,
) -> Result<(SignedSum, Magnitude, Vec<u64>)> {
    let mut j = 0;
    while j < terms {
        j += 1;
        check(run)?;
        term.multiply_shift(argument, shift, &mut product)?;
        term.divide(j);
        series.add(&term, negative && j % 2 == 1)?;
    }
    Ok((series, term, product))
}

pub(super) fn check(run: &Run) -> Result<()> {
    run.check()?;
    Ok(())
}

fn square(
    mut sum: Magnitude,
    mut copy: Magnitude,
    mut product: Vec<u64>,
    scale: u64,
    mut remaining: u64,
    mut relative: u64,
    run: &Run,
) -> Result<(Integer, u64)> {
    while remaining > 0 {
        check(run)?;
        copy.assign(&sum);
        sum.multiply_shift(&copy, scale, &mut product)?;
        relative = next_error(relative, scale)?;
        remaining -= 1;
    }
    Ok((sum.to_integer(false), relative))
}

/// One unit covers the quadratic term; refuse if it would not.
fn next_error(relative: u64, scale: u64) -> Result<u64> {
    let square = relative as u128 * relative as u128;
    if !within_unit(square, scale) {
        return Err(ArithmeticError::NotDetermined);
    }
    if relative > (u64::MAX - 3) / 2 {
        return Err(ArithmeticError::NotDetermined);
    }
    Ok(2 * relative + 3)
}

/// `E = exp 1`.
pub(crate) fn euler(precision: u64, run: &Run) -> Result<Ball> {
    point(&Dyadic::ONE, precision, run)?.to_ball()
}
