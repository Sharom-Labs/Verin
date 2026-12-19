//! Runtime high-precision arctangent and principal point angle.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer, Rounding};
use verin_execution::Run;

use super::balls::{GUARD, relative_bits, scale, widen};
use super::constants::{CONSTANT_ERROR, pi, pi_ball};
use super::fast_series;
use super::fixed::{Result, from_dyadic, power_of_two, quotient, to_ball};
use super::point_angle::{Axis, choose};

pub(super) const THRESHOLD: u64 = 2_048;

pub(super) fn atan(t: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    super::intervals::check(t)?;
    let m = t.midpoint();
    if m.is_zero() {
        return Ball::new(Dyadic::ZERO, t.radius());
    }
    let scale = precision + GUARD + relative_bits(m, precision);
    if scale > 1 << 20 {
        return Err(ArithmeticError::NotDetermined);
    }
    let abs = m.abs();
    let reciprocal = abs > Dyadic::ONE;
    let x = if reciprocal {
        Dyadic::ONE
            .divide_rounded(&abs, scale, Rounding::TowardNegativeInfinity, run)?
            .0
    } else {
        abs
    };
    let (mut result, mut error) = reduced(&from_dyadic(&x, scale), scale, run)?;
    if reciprocal {
        result = pi(scale - 1, run)?.subtract(&result);
        error += CONSTANT_ERROR + 1; // reciprocal rounding before truncation
    }
    if m.is_negative() {
        result = result.negate();
    }
    widen(to_ball(result, error + 1, -(scale as i64))?, t.radius())
}

pub(super) fn real(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    use super::intervals::{product_down, spread_over, sum_down};
    let centre = atan(&Ball::from_dyadic(x.midpoint().clone()), precision, run)?;
    let radius = x.radius();
    if radius.is_zero() {
        return Ok(centre);
    }
    // The maximum derivative is at the point nearest the origin.
    let lower = x.midpoint().abs().subtract(radius)?.max(Dyadic::ZERO);
    let square = product_down(&lower, &lower, run)?;
    spread_over(centre, radius, &sum_down(&square, &Dyadic::ONE)?, run)
}

/// For x in [1/2, 1], atan(x) = π/4 + atan((x-1)/(1+x)).
fn reduced(x: &Integer, scale: u64, run: &Run) -> Result<(Integer, u64)> {
    if x < &power_of_two(scale - 1) {
        return fast_series::odd(x, scale, true, run);
    }
    let unit = power_of_two(scale);
    let v = quotient(&x.subtract(&unit), &x.add(&unit), scale, run)?;
    let (sum, error) = fast_series::odd(&v, scale, true, run)?;
    Ok((pi(scale - 2, run)?.add(&sum), error + CONSTANT_ERROR + 1))
}

pub(super) fn angle(y: &Ball, x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    if precision < THRESHOLD {
        return super::point_angle::point_angle(y, x, precision, run);
    }
    super::intervals::check(y)?;
    super::intervals::check(x)?;
    let quadrant = choose(y, x)?;
    match quadrant {
        Axis::Vertical(up) => {
            let half = scale(&pi_ball(precision, run)?, -1)?;
            let offset = if up { half } else { half.negate() };
            offset.subtract(
                &atan(&x.divide(y, precision, run)?, precision, run)?,
                precision,
            )
        }
        _ => {
            let slope = atan(&y.divide(x, precision, run)?, precision, run)?;
            match quadrant {
                Axis::Right => Ok(slope),
                Axis::Above => slope.add(&pi_ball(precision, run)?, precision),
                Axis::Below => slope.subtract(&pi_ball(precision, run)?, precision),
                Axis::Vertical(_) => unreachable!(),
            }
        }
    }
}
