//! Square roots and integer powers of balls.

use verin_execution::Run;

use super::{Ball, bounds};
use crate::dyadic::Scaled;
use crate::{ArithmeticError, Dyadic, Rounding};

impl Ball {
    /// The square root, with its midpoint rounded to `precision` bits. A
    /// ball of negative numbers is [`ArithmeticError::SquareRootOfNegative`];
    /// a ball with both negative and nonnegative numbers is
    /// [`ArithmeticError::NotDetermined`]. Cancellable.
    pub fn square_root(&self, precision: u64, run: &Run) -> Result<Ball, ArithmeticError> {
        if self.midpoint.is_far_from(&self.radius) {
            return Err(ArithmeticError::NotDetermined);
        }
        let midpoint = Scaled::of(&self.midpoint);
        let radius = Scaled::of(&self.radius);
        let upper_sign = midpoint.add(&radius).signum();
        let lower_sign = midpoint.add(&radius.negate()).signum();
        if upper_sign < 0 {
            return Err(ArithmeticError::SquareRootOfNegative);
        }
        if lower_sign < 0 {
            return Err(ArithmeticError::NotDetermined);
        }
        if lower_sign == 0 {
            // The ball is [0, b]: its roots are [0, sqrt(b)], held by the
            // ball with midpoint and radius h / 2 for h >= sqrt(b).
            if self.midpoint.is_zero() {
                return Ok(Ball::from_dyadic(Dyadic::ZERO));
            }
            let (top, _) = self.midpoint.add_rounded(
                &self.radius,
                precision,
                Rounding::TowardPositiveInfinity,
            )?;
            let (root, _) =
                top.square_root_rounded(precision, Rounding::TowardPositiveInfinity, run)?;
            let half = root.multiply_by_power_of_two(-1)?;
            return Ok(Ball {
                radius: bounds::upper(&half)?,
                midpoint: half,
            });
        }
        // The ball is [a, b] with a > 0. For x in it,
        // |sqrt(x) - sqrt(m)| = |x - m| / (sqrt(x) + sqrt(m)) <= r / (2 sqrt(a)).
        let (root, direction) =
            self.midpoint
                .square_root_rounded(precision, Rounding::Nearest, run)?;
        let mut result_radius = bounds::rounding_error(&root, direction, precision)?;
        if !self.radius.is_zero() {
            let lower = bounds::subtract_lower(&self.midpoint, &self.radius)?;
            let (lower_root, _) = lower.square_root_rounded(
                super::RADIUS_PRECISION,
                Rounding::TowardNegativeInfinity,
                run,
            )?;
            let twice = lower_root.multiply_by_power_of_two(1)?;
            let propagated = bounds::divide_upper(&self.radius, &twice, run)?;
            result_radius = bounds::add_upper(&result_radius, &propagated)?;
        }
        Ok(Ball {
            midpoint: root,
            radius: result_radius,
        })
    }

    /// `self^exponent` by repeated squaring, each product rounded to
    /// `precision` bits; `x^0` is 1 (also for balls containing zero), and a
    /// negative exponent divides 1 by the positive power. Cancellable.
    pub fn power(&self, exponent: i64, precision: u64, run: &Run) -> Result<Ball, ArithmeticError> {
        if exponent == 0 {
            return Ok(Ball::from_dyadic(Dyadic::ONE));
        }
        // Through i128, so i64::MIN works (and Aeneas models every step).
        let magnitude = if exponent >= 0 {
            exponent as u64
        } else {
            (-(exponent as i128)) as u64
        };
        let mut bit = 63;
        while (magnitude >> bit) & 1 == 0 {
            bit -= 1;
        }
        let mut result = self.clone();
        while bit > 0 {
            bit -= 1;
            run.check()?;
            result = result.multiply(&result, precision, run)?;
            if (magnitude >> bit) & 1 == 1 {
                result = result.multiply(self, precision, run)?;
            }
        }
        if exponent > 0 {
            return Ok(result);
        }
        Ball::from_dyadic(Dyadic::ONE).divide(&result, precision, run)
    }
}
