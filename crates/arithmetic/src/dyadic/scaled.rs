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
        if self.exponent == other.exponent {
            return Scaled {
                mantissa: self.mantissa.add(&other.mantissa),
                exponent: self.exponent,
            };
        }
        if self.exponent < other.exponent {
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

    pub(crate) fn into_dyadic(self) -> Result<Dyadic, ArithmeticError> {
        Dyadic::normalize(self.mantissa, self.exponent)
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

    pub(crate) fn round(
        self,
        sticky: bool,
        precision: u64,
        rounding: Rounding,
    ) -> Result<(Dyadic, Ordering), ArithmeticError> {
        if precision == 0 {
            return Err(ArithmeticError::ZeroPrecision);
        }
        let length = self.mantissa.bit_length();
        if length <= precision {
            return Ok((
                Dyadic::normalize(self.mantissa, self.exponent)?,
                Ordering::Equal,
            ));
        }
        round_shorter(
            &self.mantissa,
            self.exponent,
            sticky,
            length - precision,
            precision,
            rounding,
        )
    }
}

/// Drop `shift > 0` low bits, rounding once. A sticky remainder from
/// division or square root is strictly below the mantissa's low bit.
/// It therefore contributes to `rest`, never to `half` or the retained
/// bits. No need to materialize a doubled magnitude with a low one.
pub(super) fn round_shorter(
    mantissa: &Integer,
    exponent: i128,
    sticky: bool,
    shift: u64,
    precision: u64,
    rounding: Rounding,
) -> Result<(Dyadic, Ordering), ArithmeticError> {
    let negative = mantissa.is_negative();
    let mut truncated = if precision <= 63 {
        mantissa.shift_right_small(shift)
    } else {
        mantissa.shift_right_toward_zero(shift)
    };
    let half = mantissa.magnitude_bit(shift - 1);
    let rest = sticky || mantissa.magnitude_has_bits_below(shift - 1);
    let inexact = half || rest;
    let up = match rounding {
        Rounding::Nearest => half && (rest || truncated.is_odd()),
        Rounding::TowardZero => false,
        Rounding::TowardPositiveInfinity => inexact && !negative,
        Rounding::TowardNegativeInfinity => inexact && negative,
    };
    if up {
        truncated = if negative {
            truncated.subtract(&Integer::ONE)
        } else {
            truncated.add(&Integer::ONE)
        };
    }
    let rounded = Dyadic::normalize(truncated, exponent + shift as i128)?;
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
