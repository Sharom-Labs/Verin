//! High-precision `exp` with adaptive fixed-point products. The retained
//! scalar kernel uses a 64-bit relative-error count; the fast path counts
//! errors in arbitrary precision so the reconstruction cannot overflow it.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer};
use verin_execution::Run;

use super::balls::{hull, one, top, widen};
use super::constants::logarithm_of_two;
use super::exponential::{exact_zero, parameters, reduction_error, reduction_integer};
use super::fixed::{Result, bits, from_dyadic, power_of_two, shift_right, taylor_length};

pub(super) const THRESHOLD: u64 = 2_048;

pub(super) fn evaluate(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    if exact_zero(x) {
        return Ok(one());
    }
    let m = x.midpoint();
    let r = x.radius();
    if *r > Dyadic::power_of_two(-1) {
        // Exp is increasing: the two endpoint results enclose the image.
        return hull(
            &point(&m.subtract(r)?, precision, run)?,
            &point(&m.add(r)?, precision, run)?,
        );
    }
    let value = point(m, precision, run)?;
    if r.is_zero() {
        return Ok(value);
    }
    // For |d| <= r <= 1/2, |exp(d) - 1| <= r + r².
    let growth = r.add(&r.multiply(r, run)?)?;
    let largest = value.midpoint().abs().add(value.radius())?;
    widen(value, &largest.multiply(&growth, run)?)
}

fn point(m: &Dyadic, precision: u64, run: &Run) -> Result<Ball> {
    if m.is_zero() {
        return Ok(one());
    }
    if m.exponent() > 62 || precision > 1 << 20 {
        return Err(ArithmeticError::NotDetermined);
    }
    let size = top(m);
    if size > 62 {
        return Err(ArithmeticError::NotDetermined);
    }
    // Small dyadics (including binary floating inputs) can keep their
    // short exact mantissa instead of introducing a long log(2) remainder.
    // A few exact halvings reduce to |u| < 1/2 for binary splitting.
    let s = (size + 1).max(0) as u64;
    let denominator_bits = s as i128 - m.exponent() as i128;
    if size <= 4 && bits(m.mantissa()) <= 64 && (1..=64).contains(&denominator_bits) {
        let result = short_dyadic(
            &m.mantissa().abs(),
            denominator_bits as u64,
            s,
            precision,
            run,
        )?;
        return if m.signum() < 0 {
            one().divide(&result, precision + super::balls::GUARD, run)
        } else {
            Ok(result)
        };
    }
    let (scale, halvings) = parameters(size, precision);
    if scale > 1 << 20 || halvings > scale {
        return Err(ArithmeticError::NotDetermined);
    }
    let scaled = from_dyadic(m, scale);
    let logarithm = logarithm_of_two(scale, run)?;
    let k = reduction_integer(m, size, &scaled, &logarithm, run)?;
    let reduced = scaled.subtract(&logarithm.multiply(&Integer::from_i64(k), run)?);
    // Check the hypotheses of the series and reduction error bound, not
    // the quality of the (possibly approximate) choice of k.
    let delta = Integer::from_i128(reduction_error(k) as i128);
    if bits(&reduced) >= scale || bits(&delta) > scale {
        return Err(ArithmeticError::NotDetermined);
    }
    let (value, relative) = evaluate_reduced(&reduced, scale, halvings, run)?;
    // The reduced exponential is below 2. The input perturbation adds
    // at most 4δ units, since |exp(d)-1| <= 2|d| for |d| <= 1.
    let error = relative.shift_left(1).add(&delta.shift_left(2));
    let exponent = k
        .checked_sub(scale as i64)
        .ok_or(ArithmeticError::ExponentOutOfRange)?;
    Ball::new(
        Dyadic::from_parts(value, exponent)?,
        &Dyadic::from_parts(error, exponent)?,
    )
}

fn evaluate_reduced(
    reduced: &Integer,
    scale: u64,
    s: u64,
    run: &Run,
) -> Result<(Integer, Integer)> {
    let shift = scale + s;
    let n = taylor_length(shift - bits(reduced), scale + 1) - 1;
    let mut term = power_of_two(scale);
    let mut sum = term.clone();
    for j in 1..=n {
        run.check()?;
        term = shift_right(&term.multiply(reduced, run)?, shift)
            .divide_floor(&Integer::from_u64(j), run)?
            .0;
        sum = sum.add(&term);
    }
    // Term errors obey e_j <= (|u| e_(j-1)+1)/j + 1 <= 2,
    // with the first division exact (j=1). The tail is <= 1 unit.
    // The sum has relative error <= 2(2n+1) units since exp(u) > 1/2.
    // A squaring propagates e -> 2e + e²/2^scale + 2 in these units,
    // since the exact exp(2^j u) is always > 1/2. Thus each step costs
    // at most 2e+3 provided the final majorant itself squares to <= 2^scale.
    reconstruct(sum, 4 * n + 2, scale, s, run)
}

fn reconstruct(
    mut sum: Integer,
    initial: u64,
    scale: u64,
    s: u64,
    run: &Run,
) -> Result<(Integer, Integer)> {
    let relative = Integer::from_u64(initial + 3).shift_left(s);
    if 2 * bits(&relative) > scale {
        return Err(ArithmeticError::NotDetermined);
    }
    for _ in 0..s {
        run.check()?;
        sum = shift_right(&sum.multiply(&sum, run)?, scale);
    }
    Ok((sum, relative))
}

/// On [a,b), products of the term ratios are `p/(q 2^d)` and
/// the sum relative to the term at a is `sum/(q 2^d)`, where
/// `d = (b-a) * denominator_bits`. Keeping the power of two separate
/// avoids multiplying it into each factorial product.
struct Split {
    p: Integer,
    q: Integer,
    sum: Integer,
}

fn split(a: u64, b: u64, p: &Integer, d: u64, run: &Run) -> Result<Split> {
    if b - a == 1 {
        let q = Integer::from_u64(a + 1);
        return Ok(Split {
            p: p.clone(),
            sum: q.shift_left(d),
            q,
        });
    }
    run.check()?;
    let mid = a + (b - a) / 2;
    let left = split(a, mid, p, d, run)?;
    let right = split(mid, b, p, d, run)?;
    let sum = left
        .sum
        .multiply(&right.q, run)?
        .shift_left((b - mid) * d)
        .add(&left.p.multiply(&right.sum, run)?);
    Ok(Split {
        p: left.p.multiply(&right.p, run)?,
        q: left.q.multiply(&right.q, run)?,
        sum,
    })
}

fn short_dyadic(p: &Integer, d: u64, s: u64, precision: u64, run: &Run) -> Result<Ball> {
    let magnitude_bits = 24; // |m| < 16, so exp(m) < 2^24
    let scale = precision + super::balls::GUARD + s + magnitude_bits;
    let n = taylor_length(d - bits(p), scale + 1);
    let value = split(0, n, p, d, run)?;
    // The exact truncated sum is positive: with |u| < 1/2 even the
    // alternating series stays at least 1 + u > 1/2. Nested floors
    // when dropping denominator powers of two are exact for a floor quotient.
    let sum = if n * d <= scale {
        value.sum.shift_left(scale - n * d)
    } else {
        shift_right(&value.sum, n * d - scale)
    }
    .divide_floor(&value.q, run)?
    .0;
    // One unit of tail plus one of truncation; dividing by exp(u) > 1/2
    // needs no more than four units of relative error.
    let (value, relative) = reconstruct(sum, 4, scale, s, run)?;
    let exponent = -(scale as i64);
    Ball::new(
        Dyadic::from_parts(value, exponent)?,
        &Dyadic::from_parts(relative.shift_left(magnitude_bits), exponent)?,
    )
}
