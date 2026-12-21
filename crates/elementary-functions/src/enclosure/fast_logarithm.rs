//! High-precision positive real logarithm. Near one, the reduced atanh
//! series avoids cancellation. At wide precisions, refining a seed
//! with small log1p corrections avoids both the long atanh series and
//! the many full-width square roots of the arithmetic-geometric mean.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer, Rounding};
use verin_execution::Run;

use super::balls::{exact, hull, one, scale as scale_ball, widen};
use super::constants::{CONSTANT_ERROR, logarithm_of_two, pi_ball};
use super::fast_root::positive_root;
use super::fast_series;
use super::fixed::{Result, bits, from_dyadic, power_of_two, quotient, shift_right, to_ball};
use super::logarithm::{normalize, working_scale};

pub(super) const THRESHOLD: u64 = 2_048;
const AGM_THRESHOLD: u64 = 8_192;

pub(super) fn positive(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    if precision < THRESHOLD {
        return super::logarithm::logarithm(x, precision, run);
    }
    super::intervals::check(x)?;
    let m = x.midpoint();
    let r = x.radius();
    if m <= r {
        return Err(ArithmeticError::NotDetermined);
    }
    let (y, k) = normalize(m)?;
    let scale = working_scale(&y, k, precision)?;
    if scale > 1 << 20 {
        return Err(ArithmeticError::NotDetermined);
    }
    let centre = if y == Dyadic::ONE {
        log_two_multiple(k as i128, scale, run)?
    } else if precision >= AGM_THRESHOLD
        && let Some(value) = short_logarithm(&y, k, scale, run)?
    {
        value
    } else if precision < AGM_THRESHOLD
        || super::balls::relative_bits(&y.subtract(&Dyadic::ONE)?, precision) >= 24
    {
        reduced_series(&y, k, scale, run)?
    } else if precision >= 16_384 {
        refine(&y, k, scale, run)?
    } else {
        reduced_agm(y, k, scale, run)?
    };
    if r.is_zero() {
        return Ok(centre);
    }
    let lower = m.subtract(r)?;
    let (spread, _) = r.divide_rounded(&lower, 30, Rounding::TowardPositiveInfinity, run)?;
    widen(centre, &spread)
}

fn log_two_multiple(k: i128, scale: u64, run: &Run) -> Result<Ball> {
    if k == 0 {
        return Ok(exact(Dyadic::ZERO));
    }
    let magnitude = Integer::from_i128(k).abs();
    let error = magnitude.multiply(&Integer::from_u64(CONSTANT_ERROR), run)?;
    let value = logarithm_of_two(scale, run)?.multiply(&Integer::from_i128(k), run)?;
    let exponent = -(scale as i64);
    Ball::new(
        Dyadic::from_parts(value, exponent)?,
        &Dyadic::from_parts(error, exponent)?,
    )
}

/// For normalized short dyadics, the atanh transform stays a short
/// exact rational instead of introducing full working-width operands.
fn short_logarithm(y: &Dyadic, k: i64, scale: u64, run: &Run) -> Result<Option<Ball>> {
    let Some(n) = y.mantissa().to_i64().filter(|n| (1..255).contains(n)) else {
        return Ok(None);
    };
    let exponent = y.exponent();
    if !(-7..=0).contains(&exponent) {
        return Ok(None);
    }
    let d = 1i64 << -exponent;
    let (p, q) = ((n - d).unsigned_abs(), (n + d) as u64);
    // The caller already handles y=1, and normalization gives 3/4<=y<3/2.
    if q > 255 {
        return Ok(None);
    }
    let magnitude = super::fast_constants::short_odd_ratio(p, q, scale, false, run)?;
    let sum = if n < d { magnitude.negate() } else { magnitude };
    let value = to_ball(sum.shift_left(1), 8, -(scale as i64))?;
    Ok(Some(
        log_two_multiple(i128::from(k), scale, run)?.add(&value, scale)?,
    ))
}

/// Keep the ratio of two short positive dyadics exact through reduction.
pub(super) fn short_ratio(
    a: &Dyadic,
    b: &Dyadic,
    precision: u64,
    run: &Run,
) -> Result<Option<Ball>> {
    let (Some(n), Some(d)) = (a.mantissa().to_i64(), b.mantissa().to_i64()) else {
        return Ok(None);
    };
    if !(1..65_536).contains(&n) || !(1..65_536).contains(&d) {
        return Ok(None);
    }
    let (mut n, mut d) = (n as u64, d as u64);
    let mut k = i128::from(a.exponent()) - i128::from(b.exponent());
    while 2 * n >= 3 * d {
        d *= 2;
        k += 1;
    }
    while 4 * n < 3 * d {
        n *= 2;
        k -= 1;
    }
    let q = n + d;
    if q > 65_535 {
        return Ok(None);
    }
    let working = precision + 64;
    let log_two = log_two_multiple(k, working, run)?;
    if n == d {
        return Ok(Some(log_two));
    }
    let value = super::fast_constants::short_odd_ratio(n.abs_diff(d), q, working, false, run)?;
    let value = if n < d { value.negate() } else { value };
    let centre = to_ball(value.shift_left(1), 8, -(working as i64))?;
    Ok(Some(log_two.add(&centre, working)?))
}

fn reduced_series(y: &Dyadic, k: i64, scale: u64, run: &Run) -> Result<Ball> {
    let (sum, error) = log_y(y, scale, run)?;
    let centre = to_ball(sum, error, -(scale as i64))?;
    log_two_multiple(k as i128, scale, run)?.add(&centre, scale)
}

fn log_y(y: &Dyadic, scale: u64, run: &Run) -> Result<(Integer, u64)> {
    let unit = power_of_two(scale);
    let y = from_dyadic(y, scale);
    let z = quotient(&y.subtract(&unit), &y.add(&unit), scale, run)?;
    let (sum, error) = fast_series::odd(&z, scale, false, run)?;
    // Truncating y perturbs log by <2 units; evaluating 2atanh at
    // the truncated z adds <3 units since |z| <= 1/4.
    Ok((sum.shift_left(1), 2 * error + 5))
}

/// Refine a lower-precision log l using log(y) = l + log(1+u),
/// where u = y exp(-l) - 1. Keeping four terms of log1p can lift
/// nearly fivefold; exp uses the short blocks of l.
fn refine(y: &Dyadic, k: i64, scale: u64, run: &Run) -> Result<Ball> {
    let mut width = 2_048;
    let (mut l, mut error) = log_y(y, width, run)?;
    while width < scale {
        // The old truncated argument differs by <1 old unit, and the
        // log derivative is <2 here. Also |exp(h)-1| <= 2|h| for these
        // small h, so the log1p tail (<= 2|u|^5) fits in one next unit.
        let accurate = width - bits(&Integer::from_u64(2 * (error + 2)));
        let next = super::fixed::refinement_width(accurate, scale);
        l = l.shift_left(next - width);
        let (inverse, e) = super::fast_exponential::burst(&l.negate(), next, run)?;
        let arg = from_dyadic(y, next);
        let u = shift_right(&arg.multiply(&inverse, run)?, next).subtract(&power_of_two(next));
        let square = shift_right(&u.multiply(&u, run)?, next);
        let cube = shift_right(&square.multiply(&u, run)?, next);
        let fourth = shift_right(&square.multiply(&square, run)?, next);
        let third = super::fast_quotient::short(&cube.abs(), 3);
        let third = if cube.is_negative() {
            third.negate()
        } else {
            third
        };
        let correction = u
            .subtract(&shift_right(&square, 1))
            .add(&third)
            .subtract(&shift_right(&fourth, 2));
        l = l.add(&correction);
        // Multiplication by y (< 3/2) and truncation cost <= 2e+1.
        // The derivative of u - u²/2 is <2; also cover its truncation
        // and Taylor tail, and <2 units for truncating the input.
        error = 4 * e + 12;
        width = next;
    }
    let centre = to_ball(l, error, -(scale as i64))?;
    log_two_multiple(k as i128, scale, run)?.add(&centre, scale)
}

/// For b = 2^-m/y, DLMF 19.8.5 and 19.12.1/3 give
/// π/(2 AGM(1,b)) = log y + (m+2)log 2 + R.
/// The expansion for R has coefficients <= 1 and factors
/// `log(1/b) + d(j)` with `0 < d(j) <= log 4`, since
/// `d(j) = 2(log 2 - Σ_(i<j)(1/(2i+1) - 1/(2i+2)))`.
/// Thus 0 <= R <= log(4/b) b²/(1-b²). Here b < 2^(-m+1)
/// and log(4/b) < m+3. The chosen m makes R < 2^-scale.
fn reduced_agm(y: Dyadic, k: i64, scale: u64, run: &Run) -> Result<Ball> {
    let log_scale = u64::from(64 - (scale + 128).leading_zeros());
    let m = scale.div_ceil(2) + log_scale + 8;
    let work = scale + 2 * log_scale + 40;
    let tiny = exact(Dyadic::power_of_two(-(m as i64)));
    let b = tiny.divide(&exact(y), work, run)?;
    let mean = agm(b, work, log_scale, run)?;
    let integral = scale_ball(&pi_ball(work, run)?, -1)?.divide(&mean, work, run)?;
    let shift = log_two_multiple(k as i128 - m as i128 - 2, work, run)?;
    widen(
        integral.add(&shift, work)?,
        &Dyadic::power_of_two(-(scale as i64)),
    )
}

fn agm(mut b: Ball, work: u64, log_scale: u64, run: &Run) -> Result<Ball> {
    let mut a = one();
    let tolerance = Dyadic::power_of_two(-((work - 16) as i64));
    for _ in 0..2 * log_scale + 16 {
        run.check()?;
        // Exact arithmetic and geometric iterates bound their common
        // limit from above and below. The numerical boxes include them.
        if a.midpoint().subtract(b.midpoint())?.abs() <= tolerance {
            return hull(&b, &a);
        }
        let next_a = scale_ball(&a.add(&b, work)?, -1)?;
        let next_b = positive_root(&a.multiply(&b, work, run)?, work, run)?;
        a = next_a;
        b = next_b;
    }
    Err(ArithmeticError::NotDetermined)
}
