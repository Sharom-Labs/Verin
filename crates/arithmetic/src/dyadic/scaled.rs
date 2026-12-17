//! The working form inside the dyadic layer: `mantissa * 2^exponent` with a
//! wide exponent and no normalization, so intermediate results never leave
//! the exponent range.

use std::cmp::Ordering;

use super::Dyadic;
use crate::{ArithmeticError, Integer, Rational, Rounding};

/// `mantissa * 2^exponent`, not necessarily normalized.
#[derive(Clone, Debug)]
pub(crate) struct Scaled {
    pub(crate) mantissa: Integer,
    pub(crate) exponent: i128,
}

impl Scaled {
    pub(crate) fn of(value: &Dyadic) -> Scaled {
        Scaled {
            mantissa: value.mantissa().clone(),
            exponent: value.exponent() as i128,
        }
    }

    pub(crate) fn negate(&self) -> Scaled {
        Scaled {
            mantissa: self.mantissa.negate(),
            exponent: self.exponent,
        }
    }

    pub(crate) fn signum(&self) -> i32 {
        self.mantissa.signum()
    }

    /// The exact sum, aligned at the smaller exponent.
    pub(crate) fn add(&self, other: &Scaled) -> Scaled {
        if self.mantissa.is_zero() {
            return other.clone();
        }
        if other.mantissa.is_zero() {
            return self.clone();
        }
        if self.exponent <= other.exponent {
            let shift = (other.exponent - self.exponent) as u64;
            Scaled {
                mantissa: self.mantissa.add(&other.mantissa.shift_left(shift)),
                exponent: self.exponent,
            }
        } else {
            let shift = (self.exponent - other.exponent) as u64;
            Scaled {
                mantissa: self.mantissa.shift_left(shift).add(&other.mantissa),
                exponent: other.exponent,
            }
        }
    }

    pub(crate) fn to_dyadic(&self) -> Result<Dyadic, ArithmeticError> {
        Dyadic::normalize(self.mantissa.clone(), self.exponent)
    }

    /// The exact value as a rational.
    pub(crate) fn to_rational(&self) -> Rational {
        let shift = self.mantissa.trailing_zero_bits();
        let mantissa = self.mantissa.shift_right_toward_zero(shift);
        let exponent = self.exponent + shift as i128;
        if mantissa.is_zero() {
            return Rational::ZERO;
        }
        if exponent >= 0 {
            return Rational::from_integer(mantissa.shift_left(exponent as u64));
        }
        // An odd numerator over a power of two is in lowest terms.
        let denominator = Integer::ONE.shift_left((-exponent) as u64);
        Rational::from_reduced_parts(mantissa, denominator)
    }

    /// Rounds the value to `precision` significant bits, and says how the
    /// result compares with the exact value.
    ///
    /// With `sticky`, the exact value lies strictly between
    /// `|mantissa| * 2^exponent` and `(|mantissa| + 1) * 2^exponent` (same
    /// sign as the mantissa, which must then be nonzero); the caller
    /// guarantees `|mantissa|` has at least `precision + 2` bits, so that
    /// open interval holds no rounding boundary and its midpoint rounds
    /// like the exact value.
    pub(crate) fn round(
        &self,
        sticky: bool,
        precision: u64,
        rounding: Rounding,
    ) -> Result<(Dyadic, Ordering), ArithmeticError> {
        if precision == 0 {
            return Err(ArithmeticError::ZeroPrecision);
        }
        let negative = self.mantissa.is_negative();
        let mut magnitude = self.mantissa.abs();
        let mut exponent = self.exponent;
        if sticky {
            magnitude = magnitude.shift_left(1).add(&Integer::ONE);
            exponent -= 1;
        }
        let length = magnitude.bit_length();
        if length <= precision {
            let exact = Dyadic::normalize(signed(negative, magnitude), exponent)?;
            return Ok((exact, Ordering::Equal));
        }
        let shift = length - precision;
        let mut truncated = magnitude.shift_right_toward_zero(shift);
        let half = magnitude.magnitude_bit(shift - 1);
        let rest = magnitude.magnitude_has_bits_below(shift - 1);
        let inexact = half || rest;
        let up = match rounding {
            Rounding::Nearest => half && (rest || truncated.is_odd()),
            Rounding::TowardZero => false,
            Rounding::TowardPositiveInfinity => inexact && !negative,
            Rounding::TowardNegativeInfinity => inexact && negative,
        };
        if up {
            truncated = truncated.add(&Integer::ONE);
        }
        let rounded = Dyadic::normalize(signed(negative, truncated), exponent + shift as i128)?;
        if !inexact {
            return Ok((rounded, Ordering::Equal));
        }
        // Rounding the magnitude up moves a positive value up and a negative
        // value down.
        let direction = if up != negative {
            Ordering::Greater
        } else {
            Ordering::Less
        };
        Ok((rounded, direction))
    }
}

fn signed(negative: bool, magnitude: Integer) -> Integer {
    if negative {
        magnitude.negate()
    } else {
        magnitude
    }
}
