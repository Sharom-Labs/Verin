//! Native proposal for the exact checker's principal power. Gaussian
//! arithmetic and validation of every real root proposal are in the core.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_kernel::Error;

pub(crate) use crate::core::gaussian::{Gaussian, PowerResult};

impl Gaussian {
    pub(crate) fn power(&self, exponent: &Gaussian, run: &Run) -> Result<PowerResult, Error> {
        if !exponent.is_real() {
            return Ok(if self.is_zero() && exponent.real.signum() <= 0 {
                PowerResult::Undefined
            } else if self.is_zero() {
                PowerResult::Value(Gaussian::ZERO)
            } else {
                PowerResult::NotExact
            });
        }
        let Some(numerator) = exponent.real.numerator().to_i64() else {
            return Ok(PowerResult::NotExact);
        };
        if exponent.real.is_integer() {
            return Ok(self.integer_power(numerator, run)?);
        }
        if self.is_zero() {
            // The denominator is positive; its size does not affect the
            // domain of a real power at zero.
            return Ok(self.power_with_root(numerator, 2, None, run)?);
        }
        let Some(degree) = exponent.real.denominator().to_i64() else {
            return Ok(PowerResult::NotExact);
        };
        let candidate = if (2..=64).contains(&degree)
            && self.is_real()
            && !self.is_zero()
            && (self.real.signum() > 0 || degree == 2)
        {
            rational_root(&self.real.abs(), degree as u32, run)?
        } else {
            None
        };
        Ok(self.power_with_root(numerator, degree, candidate, run)?)
    }
}

/// The positive `degree`-th root of a positive rational, if it is rational.
pub(super) fn rational_root(
    value: &Rational,
    degree: u32,
    run: &Run,
) -> Result<Option<Rational>, Error> {
    let (Some(numerator), Some(denominator)) = (
        integer_root(value.numerator(), degree),
        integer_root(value.denominator(), degree),
    ) else {
        return Ok(None);
    };
    Ok(Some(Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        run,
    )?))
}

/// The exact positive integer root of a value that fits in `i64`.
fn integer_root(value: &Integer, degree: u32) -> Option<i64> {
    let value = value.to_i64()?;
    if value < 0 {
        return None;
    }
    if degree == 2 {
        let root = value.isqrt();
        return (root * root == value).then_some(root);
    }
    if value <= 1 {
        return Some(value);
    }
    let bits = (64 - value.leading_zeros()).div_ceil(degree);
    let (mut low, mut high) = (1i64, 1i64 << bits);
    while low < high {
        let middle = low + (high - low + 1) / 2;
        match (middle as i128).checked_pow(degree) {
            Some(power) if power <= value as i128 => low = middle,
            _ => high = middle - 1,
        }
    }
    ((low as i128).checked_pow(degree)? == value as i128).then_some(low)
}
