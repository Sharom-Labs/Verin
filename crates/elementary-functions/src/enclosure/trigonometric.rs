//! `sin` and `cos` together: `x = n π/2 + t` with `|t| < 1`, one fixed-point
//! Taylor series for both (`t^k / k!` for every `k`, odd ones to `sin`,
//! even ones to `cos`), then the quadrant `n mod 4`.
//!
//! The series is evaluated at the midpoint; both functions have slope at
//! most one, so the radius of the argument is added to both radii.

use cedar_arithmetic::{ArithmeticError, Ball, Dyadic, Integer};
use cedar_execution::Run;

use super::balls::{GUARD, exact, one, relative_bits, top, widen};
use super::constants::{CONSTANT_ERROR, pi};
use super::fixed::{
    Result, approximate, bits, from_dyadic, power_of_two, shift_right, taylor_length, times,
    to_ball, total,
};
use super::limbs::{Magnitude, SignedSum, length_for};

/// `(sin x, cos x)` over the ball `x`.
pub(crate) fn sine_cosine(x: &Ball, precision: u64, run: &Run) -> Result<(Ball, Ball)> {
    if x.is_exact() && x.midpoint().is_zero() {
        return Ok((exact(Dyadic::ZERO), one()));
    }
    let (sine, cosine, error, scale) = point(x.midpoint(), precision, run)?;
    let exponent = -(scale as i64);
    let sine = widen(to_ball(sine, error, exponent)?, x.radius())?;
    let cosine = widen(to_ball(cosine, error, exponent)?, x.radius())?;
    Ok((sine, cosine))
}

/// `n`, the nearest integer to `m / (π/2)` (or one off it), so that
/// `t = m - n π/2` has `|t| < 1`. From a double while that is accurate
/// enough (`|m| < 2^40` puts the double within `2^-12` of `m`, so
/// `|t| <= π/2 (1/2 + 2^-11) < 0.8`), otherwise from the fixed-point values.
fn quadrant_integer(
    m: &Dyadic,
    size: i64,
    scaled: &Integer,
    half_pi: &Integer,
    run: &Run,
) -> Result<i64> {
    if size <= 40 {
        return Ok((approximate(m) / std::f64::consts::FRAC_PI_2).round() as i64);
    }
    // ⌊(2M + H) / 2H⌋, the nearest integer to M / H.
    let twice = half_pi.add(half_pi);
    let (n, _) = scaled.add(scaled).add(half_pi).divide_floor(&twice, run)?;
    n.to_i64().ok_or(ArithmeticError::NotDetermined)
}

/// `(sin m, cos m, error, scale)` for a dyadic `m` with `|m| < 2^62`: both
/// within `error` units of `2^-scale`.
///
/// Error analysis, in units of `2^-w`:
///
/// - The reduction runs at a finer scale `w' = w + size + 3`: `M` (within
///   one unit there) minus `n` times `π/2` (within 3) is within `1 + 3|n|`
///   units of `t`, at most `(1 + 3|n|) / 2^(w' - w)` units at `w`;
///   truncating to `w` adds one. Both functions have slope at most one, so
///   evaluating them at the exact point `t' = T 2^-w` instead of `t` costs
///   `δ` units, that sum rounded up.
/// - `R_0 = 2^w`, `R_k = ⌊⌊R_(k-1) T / 2^w⌋ / k⌋` stand for `t'^k / k!`:
///   `R_1 = T` exactly, and then `e_k <= (|t'| e_(k-1) + 1)/k + 1 <= 2`
///   units (induction, `|t'| < 1`).
/// - The Taylor polynomials of degree below `K` leave the Lagrange
///   remainder `|t'|^K / K!` (every derivative is at most one), below one
///   unit; each sum has at most `K/2 + 1` terms of 2 units.
pub(crate) fn point(m: &Dyadic, precision: u64, run: &Run) -> Result<(Integer, Integer, u64, u64)> {
    if m.is_zero() {
        return Ok((Integer::ZERO, Integer::ONE, 0, 0));
    }
    if m.exponent() > 62 {
        return Err(ArithmeticError::NotDetermined);
    }
    let size = top(m);
    if size > 62 {
        return Err(ArithmeticError::NotDetermined);
    }
    // Near zero sin m ≈ m: extra bits keep it relatively accurate.
    let scale = precision + GUARD + relative_bits(m, precision);
    let fine = scale + size.max(0) as u64 + 3;
    // π at scale w' - 1 is π/2 at scale w'.
    let half_pi = pi(fine - 1, run)?;
    let scaled = from_dyadic(m, fine);
    let n = quadrant_integer(m, size, &scaled, &half_pi, run)?;
    let reduced_fine = scaled.subtract(&half_pi.multiply(&Integer::from_i64(n), run)?);
    let reduced = shift_right(&reduced_fine, fine - scale);
    if bits(&reduced) > scale {
        // |t'| < 1 failed: cannot happen for the n above.
        return Err(ArithmeticError::NotDetermined);
    }
    let fine_error = total(&[1, times(CONSTANT_ERROR, n.unsigned_abs())?])?;
    let drop = (fine - scale) as u32;
    let perturbation = total(&[fine_error.checked_shr(drop).unwrap_or(0), 2])?;

    // |t'| < 2^-size_t.
    let size_t = scale - bits(&reduced);
    let length = taylor_length(size_t, scale).max(2);
    let limbs = length_for(scale);
    // Magnitudes |t'|^k / k!; the term of index k has the sign
    // (-1)^(k div 2) times the sign of t' for odd k.
    let argument = Magnitude::of(&reduced, limbs)?;
    let odd_negative = reduced.is_negative();
    let mut term = Magnitude::of(&power_of_two(scale), limbs)?;
    let mut sine = SignedSum::new(limbs);
    let mut cosine = SignedSum::new(limbs);
    cosine.add(&term, false)?;
    let mut product = Vec::new();
    for k in 1..length {
        run.check()?;
        term.multiply_shift(&argument, scale, &mut product)?;
        term.divide(k);
        let negative = ((k / 2) % 2 == 1) != (odd_negative && k % 2 == 1);
        let sum = if k % 2 == 1 { &mut sine } else { &mut cosine };
        sum.add(&term, negative)?;
    }
    let (sine, cosine) = (sine.to_integer(), cosine.to_integer());
    let error = total(&[times(2, length / 2 + 1)?, 1, perturbation])?;
    let (sine, cosine) = match n.rem_euclid(4) {
        0 => (sine, cosine),
        1 => (cosine, sine.negate()),
        2 => (sine.negate(), cosine.negate()),
        _ => (cosine.negate(), sine),
    };
    Ok((sine, cosine, error, scale))
}
