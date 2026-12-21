//! High-precision circular functions. Halving trades Taylor terms for
//! complex squarings, and all products use the adaptive integer multiplier.

use verin_arithmetic::{ArithmeticError, Ball, Integer};
use verin_execution::Run;

use super::balls::{GUARD, top, widen};
use super::constants::pi;
use super::fixed::{Result, bits, from_dyadic, power_of_two, shift_right, taylor_length, to_ball};
use super::series_multiply::multiply;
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
    if m.exponent() > 62 || precision > 1 << 20 {
        return Err(ArithmeticError::NotDetermined);
    }
    let size = top(m);
    let halves = (size + 1).max(0) as u64;
    let d = halves as i128 - m.exponent() as i128;
    if size <= 2 && bits(m.mantissa()) <= 32 && (1..=32).contains(&d) {
        let scale = precision + GUARD;
        let (mut sine, cosine, error) =
            short_dyadic(&m.mantissa().abs(), d as u64, halves, scale, run)?;
        if m.is_negative() {
            sine = sine.negate();
        }
        let ball = |value| widen(to_ball(value, error, -(scale as i64))?, x.radius());
        return Ok((ball(sine)?, ball(cosine)?));
    }
    if precision >= super::dyadic_series::BURST_THRESHOLD && size <= 2 {
        let halves = size.max(0) as u64;
        let scale = precision + GUARD;
        let guard = 3 * halves;
        let work = scale + guard;
        let reduced = from_dyadic(m, work - halves);
        let (sine, cosine, error) = burst_pair(&reduced, work, run)?;
        let (sine, cosine) = square_pair(sine, cosine, halves, work, run)?;
        // Range reduction truncates the angle by <1 working cell,
        // which moves its unit rotation by <1 cell in Euclidean norm.
        // Squaring amplifies this and the component errors by at most
        // eight per step, as in the short-dyadic path.
        let radius = 2 * error + 2;
        let ball = |value| {
            widen(
                to_ball(shift_right(&value, guard), radius, -(scale as i64))?,
                x.radius(),
            )
        };
        return Ok((ball(sine)?, ball(cosine)?));
    }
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
    let (sin, cos, error) = if precision >= super::dyadic_series::BURST_THRESHOLD {
        burst_pair(&reduced, scale, run)?
    } else {
        reduced_pair(&reduced, scale, run)?
    };
    let (sin, cos) = rotate(sin, cos, quadrant);
    // As in the small-precision path, account for π reduction and the
    // input radius separately: sine and cosine are both 1-Lipschitz.
    let error = error + ((super::exponential::reduction_error(quadrant) >> extra) + 2) as u64;
    let ball = |value| widen(to_ball(value, error, -(scale as i64))?, x.radius());
    Ok((ball(sin)?, ball(cos)?))
}

/// Multiply unit rotations for exact dyadic chunks of the argument. The
/// chunk with the widest mantissa also has the smallest magnitude, so
/// the full-width input does not force full-width products at every term.
pub(super) fn burst_pair(t: &Integer, scale: u64, run: &Run) -> Result<(Integer, Integer, u64)> {
    const EXTRA: u64 = 12;
    let work = scale + EXTRA;
    let unit = power_of_two(work);
    let (mut sin, mut cos) = (Integer::ZERO, unit.clone());
    let mut error = 0u64;
    for (p, d) in super::dyadic_series::Chunks::new(&t.abs(), scale).aligned() {
        if error == 0 {
            (sin, cos) = split_pair::<false>(&p, d, work, run)?;
        } else {
            // Rotate by 1 + (c - 1) + i*s. Split only the small
            // components that differ from the identity. Translating by
            // an exact grid point does not enlarge the truncation bound.
            let (s, delta) = rotation_delta(&p, d, work, run)?;
            let a = multiply(&cos, &delta, run)?;
            let b = multiply(&sin, &s, run)?;
            let cross = multiply(&cos.add(&sin), &delta.add(&s), run)?;
            sin = sin.add(&shift_right(&cross.subtract(&a).subtract(&b), work));
            cos = cos.add(&shift_right(&a.subtract(&b), work));
        }
        // An exact rotation preserves Euclidean error. The rounded
        // rotation has Euclidean error < 3 units, applied to a vector
        // of norm < 2 (the accumulated error is < 8*18 units).
        // Truncating two components adds < 2 more units.
        error += 8;
    }
    if t.is_negative() {
        sin = sin.negate();
    }
    Ok((
        shift_right(&sin, EXTRA),
        shift_right(&cos, EXTRA),
        error.div_ceil(1 << EXTRA) + 1,
    ))
}

fn rotation_delta(p: &Integer, d: u64, work: u64, run: &Run) -> Result<(Integer, Integer)> {
    let small = d - bits(p);
    // Late burst chunks need few terms. Truncate after each term rather
    // than constructing a common denominator on the full input grid.
    const GUARD: u64 = 6;
    let fine = work + GUARD;
    if small == 0 || fine.div_ceil(small) > 16 {
        return split_pair::<true>(p, d, work, run);
    }
    let end = fine.div_ceil(small);
    let mut term = power_of_two(fine);
    let (mut sin, mut delta) = (Integer::ZERO, Integer::ZERO);
    for k in 1..end {
        run.check()?;
        let product = multiply(&term, p, run)?;
        term = super::fast_quotient::short(&shift_right(&product, d), k as u32);
        let sum = if k % 2 == 1 { &mut sin } else { &mut delta };
        *sum = if (k / 2) % 2 == 1 {
            sum.subtract(&term)
        } else {
            sum.add(&term)
        };
    }
    // Each term's error is less than two fine units: the new floor
    // costs <1 and multiplication by |t| <= 1/2 shrinks prior error.
    // The alternating tails cost at most one fine unit each. Fewer
    // than 16 terms and the final shift cost <2 output units in all.
    Ok((shift_right(&sin, GUARD), shift_right(&delta, GUARD)))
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
    (sin, cos) = square_pair(sin, cos, halves, work, run)?;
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

fn short_dyadic(
    p: &Integer,
    d: u64,
    halves: u64,
    scale: u64,
    run: &Run,
) -> Result<(Integer, Integer, u64)> {
    let guard = 3 * halves;
    let work = scale + guard;
    let (s, c) = split_pair::<false>(p, d, work, run)?;
    let (s, c) = square_pair(s, c, halves, work, run)?;
    // Tail plus division is <2 per component, hence <4 Euclidean;
    // the same 8-fold growth bound and final truncation as above apply.
    Ok((shift_right(&s, guard), shift_right(&c, guard), 5))
}

fn split_pair<const DELTA: bool>(
    p: &Integer,
    d: u64,
    work: u64,
    run: &Run,
) -> Result<(Integer, Integer)> {
    let terms = taylor_length(d - bits(p), work + 1).div_ceil(2);
    let square = p.multiply(p, run)?.negate();
    // The base terms use (2j+1)!; weighting by 2j+1 yields the cosine
    // terms with denominator (2j)!. Evaluate both with one split tree.
    let [s, c] = super::dyadic_series::sums(
        0..terms,
        (&square, 2 * d),
        [(p, d), (&Integer::ONE, 0)],
        |j| {
            let cosine = if DELTA && j == 0 { 0 } else { 2 * j + 1 };
            ((2 * j + 2) * (2 * j + 3), [1, cosine])
        },
        work,
        run,
    )?;
    Ok((s, c))
}

fn square_pair(
    mut sin: Integer,
    mut cos: Integer,
    halves: u64,
    scale: u64,
    run: &Run,
) -> Result<(Integer, Integer)> {
    for _ in 0..halves {
        let twice_sin_cos = sin.multiply(&cos, run)?.shift_left(1);
        let cos2_minus_sin2 = cos.add(&sin).multiply(&cos.subtract(&sin), run)?;
        sin = shift_right(&twice_sin_cos, scale);
        cos = shift_right(&cos2_minus_sin2, scale);
    }
    Ok((sin, cos))
}
