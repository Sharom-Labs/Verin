//! Sums, differences, products, and quotients of balls.

use verin_execution::Run;

use super::{Ball, bounds};
use crate::{ArithmeticError, Dyadic, Rounding};

impl Ball {
    /// The sum, with its midpoint rounded to `precision` bits.
    pub fn add(&self, other: &Ball, precision: u64) -> Result<Ball, ArithmeticError> {
        let (midpoint, direction) =
            self.midpoint
                .add_rounded(&other.midpoint, precision, Rounding::Nearest)?;
        let deviation = bounds::rounding_error(&midpoint, direction, precision)?;
        let radius =
            bounds::add_upper(&bounds::add_upper(&self.radius, &other.radius)?, &deviation)?;
        Ok(Ball { midpoint, radius })
    }

    /// The difference, with its midpoint rounded to `precision` bits.
    pub fn subtract(&self, other: &Ball, precision: u64) -> Result<Ball, ArithmeticError> {
        self.add(&other.negate(), precision)
    }

    /// The product, with its midpoint rounded to `precision` bits.
    /// Cancellable.
    ///
    /// `|x y - m n| <= |m| s + |n| r + r s` for `|x - m| <= r` and
    /// `|y - n| <= s`.
    pub fn multiply(
        &self,
        other: &Ball,
        precision: u64,
        run: &Run,
    ) -> Result<Ball, ArithmeticError> {
        let (midpoint, direction) =
            self.midpoint
                .multiply_rounded(&other.midpoint, precision, Rounding::Nearest, run)?;
        let mut radius = bounds::rounding_error(&midpoint, direction, precision)?;
        if !other.radius.is_zero() {
            let term = bounds::multiply_upper(
                &bounds::magnitude_upper(&self.midpoint)?,
                &other.radius,
                run,
            )?;
            radius = bounds::add_upper(&radius, &term)?;
        }
        if !self.radius.is_zero() {
            let term = bounds::multiply_upper(
                &bounds::magnitude_upper(&other.midpoint)?,
                &self.radius,
                run,
            )?;
            radius = bounds::add_upper(&radius, &term)?;
            let cross = bounds::multiply_upper(&self.radius, &other.radius, run)?;
            radius = bounds::add_upper(&radius, &cross)?;
        }
        Ok(Ball { midpoint, radius })
    }

    /// The quotient, with its midpoint rounded to `precision` bits.
    /// Dividing by the exact zero is [`ArithmeticError::DivisionByZero`];
    /// dividing by any other ball that contains zero is
    /// [`ArithmeticError::NotDetermined`]. Cancellable.
    ///
    /// `|x / y - m / n| <= (|m| s + |n| r) / (|n| (|n| - s))` for
    /// `|x - m| <= r`, `|y - n| <= s`, and `|n| > s`.
    pub fn divide(&self, other: &Ball, precision: u64, run: &Run) -> Result<Ball, ArithmeticError> {
        if other.midpoint.is_zero() && other.radius.is_zero() {
            return Err(ArithmeticError::DivisionByZero);
        }
        if other.contains_zero() {
            return Err(ArithmeticError::NotDetermined);
        }
        let (midpoint, direction) =
            self.midpoint
                .divide_rounded(&other.midpoint, precision, Rounding::Nearest, run)?;
        let mut radius = bounds::rounding_error(&midpoint, direction, precision)?;
        if self.radius.is_zero() && other.radius.is_zero() {
            return Ok(Ball { midpoint, radius });
        }
        let mut numerator = Dyadic::ZERO;
        if !other.radius.is_zero() {
            numerator = bounds::multiply_upper(
                &bounds::magnitude_upper(&self.midpoint)?,
                &other.radius,
                run,
            )?;
        }
        if !self.radius.is_zero() {
            let term = bounds::multiply_upper(
                &bounds::magnitude_upper(&other.midpoint)?,
                &self.radius,
                run,
            )?;
            numerator = bounds::add_upper(&numerator, &term)?;
        }
        // Positive: |n| > s, and rounding down never reaches zero.
        let gap = bounds::subtract_lower(&other.midpoint.abs(), &other.radius)?;
        let denominator =
            bounds::multiply_lower(&bounds::magnitude_lower(&other.midpoint)?, &gap, run)?;
        let propagated = bounds::divide_upper(&numerator, &denominator, run)?;
        radius = bounds::add_upper(&radius, &propagated)?;
        Ok(Ball { midpoint, radius })
    }
}
