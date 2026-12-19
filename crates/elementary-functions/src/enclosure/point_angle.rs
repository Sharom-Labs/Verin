//! The angle of a point: `arg(x + iy)` for real balls, in `(-π, π]`, and
//! the two-argument `arctan(x=x, y=y)` built on it.
//!
//! Each form `atan(y/x)`, `±π/2 - atan(x/y)`, `atan(y/x) ± π` is used only
//! where it holds on the whole box, preferring the one whose quotient is at
//! most one in size (so `atan`'s slope bound of one stays tight). The angle
//! is continuous on the box when the box avoids the origin and does not
//! cross the negative real axis; a box reaching that axis from above
//! (`y >= 0`) takes `π` there.

use verin_arithmetic::Ball;
use verin_execution::Run;
use verin_kernel::Error;

use super::balls::{GUARD, scale};
use super::complex::Complex;
use super::constants::pi_ball;
use super::intervals::{Result, is_real, is_zero, negative, nonnegative, positive, undefined};
use super::inverse_tangent::inverse_tangent;

/// `arg(x + iy)` over the box; a box touching the origin or crossing the
/// cut cannot be decided.
pub(crate) fn point_angle(y: &Ball, x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    super::intervals::check(y)?;
    super::intervals::check(x)?;
    let axis = choose(y, x)?;
    match axis {
        Axis::Right => inverse_tangent(&y.divide(x, precision, run)?, precision, run),
        Axis::Above => {
            let angle = inverse_tangent(&y.divide(x, precision, run)?, precision, run)?;
            pi_ball(precision, run)?.add(&angle, precision)
        }
        Axis::Below => {
            let angle = inverse_tangent(&y.divide(x, precision, run)?, precision, run)?;
            angle.subtract(&pi_ball(precision, run)?, precision)
        }
        Axis::Vertical(up) => {
            let half_pi = scale(&pi_ball(precision, run)?, -1)?;
            let angle = inverse_tangent(&x.divide(y, precision, run)?, precision, run)?;
            let quarter = if up { half_pi } else { half_pi.negate() };
            quarter.subtract(&angle, precision)
        }
    }
}

pub(super) enum Axis {
    Right,
    Above,
    Below,
    Vertical(bool),
}

pub(super) fn choose(y: &Ball, x: &Ball) -> Result<Axis> {
    let x_wins = x.midpoint().abs() >= y.midpoint().abs();
    let up = positive(y)?;
    let down = negative(y)?;
    if !x_wins && (up || down) {
        return Ok(Axis::Vertical(up));
    }
    if positive(x)? {
        return Ok(Axis::Right);
    }
    if negative(x)? {
        if nonnegative(y)? {
            return Ok(Axis::Above);
        }
        if down {
            return Ok(Axis::Below);
        }
    }
    if up || down {
        return Ok(Axis::Vertical(up));
    }
    Err(verin_arithmetic::ArithmeticError::NotDetermined)
}

/// `arctan(x=x, y=y) = arg(x + iy)` for real `y` and `x`, not both zero.
/// Undefined when an argument is nowhere real or both are exactly zero.
pub(crate) fn arctan_xy(
    x: &Complex,
    y: &Complex,
    precision: u64,
    run: &Run,
) -> std::result::Result<Complex, Error> {
    if !y.imaginary.contains_zero() || !x.imaginary.contains_zero() {
        return Err(undefined(
            "arctan(x=…, y=…) is undefined for non-real arguments",
        ));
    }
    if is_zero(&y.real) && is_zero(&x.real) {
        return Err(undefined("arctan(x=…, y=…) is undefined at the origin"));
    }
    if !is_real(y) || !is_real(x) {
        return Err(Error::from(
            verin_arithmetic::ArithmeticError::NotDetermined,
        ));
    }
    let angle = point_angle(&y.real, &x.real, precision + GUARD, run)?;
    Ok(Complex::real(angle))
}
