//! The angle of a point: `arg(x + iy)` for real balls, in `(-π, π]`, and
//! the two-argument `arctan2(y, x)` built on it.
//!
//! Each form `atan(y/x)`, `±π/2 - atan(x/y)`, `atan(y/x) ± π` is used only
//! where it holds on the whole box, preferring the one whose quotient is at
//! most one in size (so `atan`'s slope bound of one stays tight). The angle
//! is continuous on the box when the box avoids the origin and does not
//! cross the negative real axis; a box reaching that axis from above
//! (`y >= 0`) takes `π` there.

use cedar_arithmetic::Ball;
use cedar_execution::Run;
use cedar_kernel::Error;

use super::balls::{GUARD, scale};
use super::complex::Complex;
use super::constants::pi_ball;
use super::intervals::{Result, is_real, is_zero, negative, nonnegative, positive, undefined};
use super::inverse_tangent::inverse_tangent;

/// `arg(x + iy)` over the box; a box touching the origin or crossing the
/// cut cannot be decided.
pub(crate) fn point_angle(y: &Ball, x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    let x_wins = x.midpoint().abs() >= y.midpoint().abs();
    let y_positive = positive(y)?;
    let y_negative = negative(y)?;
    let y_signed = y_positive || y_negative;
    if positive(x)? && (x_wins || !y_signed) {
        return inverse_tangent(&y.divide(x, precision, run)?, precision, run);
    }
    if negative(x)? {
        if nonnegative(y)? && (x_wins || !y_positive) {
            let angle = inverse_tangent(&y.divide(x, precision, run)?, precision, run)?;
            return pi_ball(precision, run)?.add(&angle, precision);
        }
        if y_negative && x_wins {
            let angle = inverse_tangent(&y.divide(x, precision, run)?, precision, run)?;
            return angle.subtract(&pi_ball(precision, run)?, precision);
        }
    }
    if y_signed {
        let half_pi = scale(&pi_ball(precision, run)?, -1)?;
        let angle = inverse_tangent(&x.divide(y, precision, run)?, precision, run)?;
        let quarter = if y_positive {
            half_pi
        } else {
            half_pi.negate()
        };
        return quarter.subtract(&angle, precision);
    }
    Err(cedar_arithmetic::ArithmeticError::NotDetermined)
}

/// `arctan2(y, x) = arg(x + iy)` for real `y` and `x`, not both zero.
/// Undefined when an argument is nowhere real or both are exactly zero.
pub(crate) fn arctan2(
    y: &Complex,
    x: &Complex,
    precision: u64,
    run: &Run,
) -> std::result::Result<Complex, Error> {
    if !y.imaginary.contains_zero() || !x.imaginary.contains_zero() {
        return Err(undefined("arctan2 is undefined for non-real arguments"));
    }
    if is_zero(&y.real) && is_zero(&x.real) {
        return Err(undefined("arctan2 is undefined at the origin"));
    }
    if !is_real(y) || !is_real(x) {
        return Err(Error::from(
            cedar_arithmetic::ArithmeticError::NotDetermined,
        ));
    }
    let angle = point_angle(&y.real, &x.real, precision + GUARD, run)?;
    Ok(Complex::real(angle))
}
