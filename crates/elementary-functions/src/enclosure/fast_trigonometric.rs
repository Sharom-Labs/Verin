//! High-precision circular functions. Halving trades Taylor terms for
//! complex squarings, and all products use the adaptive integer multiplier.

use verin_arithmetic::{ArithmeticError, Ball, Integer};
use verin_execution::Run;

use super::balls::{top, widen};
use super::constants::pi;
use super::fixed::{Result, bits, from_dyadic, power_of_two, shift_right, taylor_length, to_ball};
use super::trigonometric::{parameters, quadrant_integer, rotate};

pub(super) fn evaluate(x: &Ball, precision: u64, run: &Run) -> Result<(Ball, Ball)> {
    if x.midpoint().is_zero() {
        let zero = super::balls::zero();
        return Ok((
            widen(zero, x.radius())?,
            widen(super::balls::one(), x.radius())?,
        ));
    }
    let m = x.midpoint();
    let size = top(m);
    let (scale, extra) = parameters(m, size, precision);
    if size > 62 || scale > 1048576 {
        return Err(ArithmeticError::NotDetermined);
    }
    let fine = scale + extra;
    let half_pi = pi(fine - 1, run)?;
    let scaled = from_dyadic(m, fine);
    let quadrant = quadrant_integer(m, size, &scaled, &half_pi, run)?;
    let reduced = scaled.subtract(&half_pi.multiply(&Integer::from_i64(quadrant), run)?);
    let reduced = shift_right(&reduced, extra);
    if bits(&reduced) > scale {
        return Err(ArithmeticError::NotDetermined);
    }
    let (sin, cos, error) = reduced_pair(&reduced, scale, run)?;
    let (sin, cos) = rotate(sin, cos, quadrant);
    // As in the small-precision path, account for π reduction and the
    // input radius separately: sine and cosine are both 1-Lipschitz.
    let error = error + ((super::exponential::reduction_error(quadrant) >> extra) + 2) as u64;
    let ball = |value| widen(to_ball(value, error, -(scale as i64))?, x.radius());
    Ok((ball(sin)?, ball(cos)?))
}

fn reduced_pair(t: &Integer, scale: u64, run: &Run) -> Result<(Integer, Integer, u64)> {
    // O(sqrt(scale)) terms and squarings. Keep three extra bits per
    // squaring to absorb error growth, without enlarging the output radius.
    let halves = scale.isqrt() / 2;
    let guard = 3 * halves;
    let work = scale + guard;
    let argument = t.shift_left(guard - halves);
    let length = taylor_length(work - bits(&argument), work + 1);
    let (mut sin, mut cos) = series(&argument, work, length, run)?;
    // The Taylor bound is two units per term plus one per remainder.
    // Euclidean error in the pair is less than twice the component bound.
    let error = 2 * (2 * (length / 2 + 1) + 1);
    // z ↦ z² sends Euclidean error e to at most (2+e)e, since the
    // exact complex number has norm 1. At the working scale e < 1
    // throughout (error * 8^halves / 2^work = error / 2^scale).
    // Two truncated components add < 2 units, so 8-fold growth covers
    // each step, even including arithmetic rounding.
    for _ in 0..halves {
        let twice_sin_cos = sin.multiply(&cos, run)?.shift_left(1);
        let cos2_minus_sin2 = cos.add(&sin).multiply(&cos.subtract(&sin), run)?;
        sin = shift_right(&twice_sin_cos, work);
        cos = shift_right(&cos2_minus_sin2, work);
    }
    Ok((
        shift_right(&sin, guard),
        shift_right(&cos, guard),
        error + 1,
    ))
}

fn series(t: &Integer, scale: u64, length: u64, run: &Run) -> Result<(Integer, Integer)> {
    // Positive magnitudes, truncated twice as in the direct Taylor path.
    let argument = t.abs();
    let mut term = power_of_two(scale);
    let mut sin = Integer::ZERO;
    let mut cos = term.clone();
    for k in 1..length {
        super::exponential::check(run)?;
        term = shift_right(&term.multiply(&argument, run)?, scale)
            .divide_floor(&Integer::from_u64(k), run)?
            .0;
        let sum = if k % 2 == 1 { &mut sin } else { &mut cos };
        *sum = if (k / 2) % 2 == 1 {
            sum.subtract(&term)
        } else {
            sum.add(&term)
        };
    }
    Ok((if t.is_negative() { sin.negate() } else { sin }, cos))
}
