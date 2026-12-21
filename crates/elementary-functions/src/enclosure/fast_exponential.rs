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
    if precision >= super::dyadic_series::BURST_THRESHOLD && size <= 2 {
        return direct_burst(m, size.max(0) as u64, precision, run);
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
    // A small reduced argument is cheap to split even at intermediate
    // precision; it skips the initial Taylor work when its prefix is zero.
    let (value, series_error) =
        if precision >= super::dyadic_series::BURST_THRESHOLD || bits(&reduced) + 4 <= scale {
            let (value, error) = burst(&reduced, scale, run)?;
            (value, Integer::from_u64(error))
        } else {
            let (value, relative) = evaluate_reduced(&reduced, scale, halvings, run)?;
            (value, relative.shift_left(1))
        };
    // The reduced exponential is below 2. The input perturbation adds
    // at most 4δ units, since |exp(d)-1| <= 2|d| for |d| <= 1.
    let error = series_error.add(&delta.shift_left(2));
    let exponent = k
        .checked_sub(scale as i64)
        .ok_or(ArithmeticError::ExponentOutOfRange)?;
    Ball::new(
        Dyadic::from_parts(value, exponent)?,
        &Dyadic::from_parts(error, exponent)?,
    )
}

/// A few dyadic halvings suffice on bounded arguments, without a cold
/// logarithm-of-two computation. Use the common fixed-grid error proof
/// for the reconstruction; negative arguments needing squaring use exp(-x).
fn direct_burst(m: &Dyadic, halvings: u64, precision: u64, run: &Run) -> Result<Ball> {
    let scale = precision + super::balls::GUARD + 6;
    let negative = m.is_negative() && halvings != 0;
    let reduced = from_dyadic(m, scale - halvings);
    let reduced = if negative { reduced.negate() } else { reduced };
    let (value, error) = burst(&reduced, scale, run)?;
    // Truncating the argument on [-1,1] adds <3 cells to the value.
    let units = error + 3;
    let exponent = -(scale as i64);
    if halvings == 0 {
        return super::fixed::to_ball(value, units, exponent);
    }
    // The reconstruction here starts at exp(u) >= 1. Convert the
    // relative error to absolute using exp(|m|) < exp(4) < 2^6.
    let (value, relative) = reconstruct(value, units, scale, halvings, run)?;
    let ball = Ball::new(
        Dyadic::from_parts(value, exponent)?,
        &Dyadic::from_parts(relative.shift_left(6), exponent)?,
    )?;
    if negative {
        super::fast_quotient::divide_ball(&one(), &ball, precision + super::balls::GUARD, run)
    } else {
        Ok(ball)
    }
}

/// Evaluate exp of a full-width reduced argument by multiplying the
/// exponentials of its exact binary chunks. Long chunks have tiny magnitude:
/// their exact intermediate products do not grow with both the full input
/// precision and the number of terms of the unreduced series.
pub(super) fn burst(t: &Integer, scale: u64, run: &Run) -> Result<(Integer, u64)> {
    const GUARD: u64 = 12;
    let work = scale + GUARD;
    let unit = power_of_two(work);
    let mut product = unit.clone();
    let mut error = 0u64;
    for (p, d) in super::dyadic_series::Chunks::new(t, scale).aligned() {
        let terms = taylor_length(d - bits(&p), work + 1);
        // A later factor is 1 plus a small correction. Evaluate only the
        // correction, so neither splitting nor the product carries the
        // exact identity around (or a run of ones just below it).
        if error == 0 {
            product = super::dyadic_series::bounded_sum(
                0..terms,
                (&p, d),
                (&Integer::ONE, 0),
                |j| j + 1,
                work,
                run,
            )?;
        } else {
            let delta = super::dyadic_series::bounded_sum(
                1..terms,
                (&p, d),
                (&p, d),
                |j| j + 1,
                work,
                run,
            )?;
            // Dropping this many low bits of the prefix product changes
            // the unrounded correction by less than one working unit.
            let drop = work.saturating_sub(delta.bit_length());
            let change = shift_right(
                &super::series_multiply::multiply(&shift_right(&product, drop), &delta, run)?,
                work - drop,
            );
            product = product.add(&change);
        }
        // The factor's tail and evaluation together cost <= 4 units.
        // Exact prefix exponentials are < e, and the approximate ones
        // stay < 4: the bound below stays below 512 units in at most 18
        // chunks. Each later |chunk| < 2^-8, amplifying existing error
        // by at most 1+1/128. Truncating the correction after dropping
        // low prefix bits adds less than two units.
        error += error.div_ceil(128) + 18;
    }
    Ok((shift_right(&product, GUARD), error.div_ceil(1 << GUARD) + 1))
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

fn short_dyadic(p: &Integer, d: u64, s: u64, precision: u64, run: &Run) -> Result<Ball> {
    let magnitude_bits = 24; // |m| < 16, so exp(m) < 2^24
    let scale = precision + super::balls::GUARD + s + magnitude_bits;
    let n = taylor_length(d - bits(p), scale + 1);
    // The exact truncated sum of exp(u) is positive.
    let sum = super::dyadic_series::sum(0..n, (p, d), (&Integer::ONE, 0), |j| j + 1, scale, run)?;
    // One unit of tail plus one of truncation; dividing by exp(u) > 1/2
    // needs no more than four units of relative error.
    let (value, relative) = reconstruct(sum, 4, scale, s, run)?;
    let exponent = -(scale as i64);
    Ball::new(
        Dyadic::from_parts(value, exponent)?,
        &Dyadic::from_parts(relative.shift_left(magnitude_bits), exponent)?,
    )
}
