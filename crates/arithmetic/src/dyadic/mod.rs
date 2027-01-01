//! Dyadic rationals `mantissa * 2^exponent`: the exact values that binary
//! floating point and ball arithmetic are built on.
//!
//! Sums, differences, and products of dyadic rationals are dyadic, so those
//! are exact here; [`rounded`] has the correctly rounded operations.

mod rounded;
mod rounding;
mod scaled;

pub use rounding::Rounding;
pub(crate) use scaled::Scaled;

use std::cmp::Ordering;

use verin_execution::Run;

use crate::magnitude;
use crate::{ArithmeticError, Integer, Rational};

/// A dyadic rational `mantissa * 2^exponent`.
///
/// Invariant: the mantissa is odd, or zero with a zero exponent. The form is
/// unique, so derived equality and hashing are value equality and hashing.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Dyadic {
    mantissa: Integer,
    exponent: i64,
}

/// The longest shift of an exact sum: 8 MB.
const MOST_ALIGNED_BITS: i128 = 1 << 26;

impl Dyadic {
    pub const ZERO: Dyadic = Dyadic {
        mantissa: Integer::ZERO,
        exponent: 0,
    };
    pub const ONE: Dyadic = Dyadic {
        mantissa: Integer::ONE,
        exponent: 0,
    };

    /// The integer as a dyadic rational (exact).
    pub fn from_integer(value: &Integer) -> Dyadic {
        let shift = value.trailing_zero_bits();
        Dyadic {
            mantissa: value.shift_right_toward_zero(shift),
            // At most the bit length, so well inside the `i64` range.
            exponent: if value.is_zero() { 0 } else { shift as i64 },
        }
    }

    /// `mantissa * 2^exponent`.
    pub fn from_parts(mantissa: Integer, exponent: i64) -> Result<Dyadic, ArithmeticError> {
        Dyadic::normalize(mantissa, exponent as i128)
    }

    /// `2^exponent`.
    pub fn power_of_two(exponent: i64) -> Dyadic {
        Dyadic {
            mantissa: Integer::ONE,
            exponent,
        }
    }

    /// Odd, or zero.
    pub fn mantissa(&self) -> &Integer {
        &self.mantissa
    }

    pub fn exponent(&self) -> i64 {
        self.exponent
    }

    pub fn is_zero(&self) -> bool {
        self.mantissa.is_zero()
    }

    pub fn is_negative(&self) -> bool {
        self.mantissa.is_negative()
    }

    /// -1, 0, or 1.
    pub fn signum(&self) -> i32 {
        self.mantissa.signum()
    }

    pub fn negate(&self) -> Dyadic {
        Dyadic {
            mantissa: self.mantissa.negate(),
            exponent: self.exponent,
        }
    }

    pub fn abs(&self) -> Dyadic {
        Dyadic {
            mantissa: self.mantissa.abs(),
            exponent: self.exponent,
        }
    }

    /// `self * 2^exponent` (exact).
    pub fn multiply_by_power_of_two(&self, exponent: i64) -> Result<Dyadic, ArithmeticError> {
        if self.is_zero() {
            return Ok(Dyadic::ZERO);
        }
        Dyadic::normalize(
            self.mantissa.clone(),
            self.exponent as i128 + exponent as i128,
        )
    }

    /// Whether an exact sum of the two would fill the memory.
    #[allow(clippy::manual_range_contains)] // Keep range traits out of extraction.
    pub(crate) fn is_far_from(&self, other: &Dyadic) -> bool {
        if self.is_zero() || other.is_zero() {
            return false;
        }
        let gap = self.exponent as i128 - other.exponent as i128;
        gap > MOST_ALIGNED_BITS || gap < -MOST_ALIGNED_BITS
    }

    /// The exact sum. [`ArithmeticError::NotDetermined`] if the exponents are
    /// so far apart that it would fill the memory, as for `2^(2^50) + 1`.
    pub fn add(&self, other: &Dyadic) -> Result<Dyadic, ArithmeticError> {
        if self.is_far_from(other) {
            return Err(ArithmeticError::NotDetermined);
        }
        Scaled::of(self).add(&Scaled::of(other)).into_dyadic()
    }

    /// The exact difference.
    pub fn subtract(&self, other: &Dyadic) -> Result<Dyadic, ArithmeticError> {
        self.add(&other.negate())
    }

    /// The exact product. Cancellable: large products check `run`.
    pub fn multiply(&self, other: &Dyadic, run: &Run) -> Result<Dyadic, ArithmeticError> {
        // Odd times odd is odd: no normalization beyond the range check.
        let mantissa = self.mantissa.multiply(&other.mantissa, run)?;
        Dyadic::normalize(mantissa, self.exponent as i128 + other.exponent as i128)
    }

    /// `self` rounded to `precision` significant bits, and how the result
    /// compares with `self` (`Equal` when exact).
    pub fn round(
        &self,
        precision: u64,
        rounding: Rounding,
    ) -> Result<(Dyadic, Ordering), ArithmeticError> {
        if precision == 0 {
            return Err(ArithmeticError::ZeroPrecision);
        }
        let length = self.mantissa.bit_length();
        if length <= precision {
            return Ok((self.clone(), Ordering::Equal));
        }
        scaled::round_shorter(
            &self.mantissa,
            self.exponent as i128,
            false,
            length - precision,
            precision,
            rounding,
        )
    }

    /// The exact value as a rational.
    pub fn to_rational(&self) -> Rational {
        Scaled::of(self).to_rational()
    }

    /// The position just above the top bit: `2^(top - 1) <= |self| < 2^top`.
    /// Meaningless for zero.
    pub(crate) fn top(&self) -> i128 {
        self.exponent as i128 + self.mantissa.bit_length() as i128
    }

    /// The unique form of `mantissa * 2^exponent`.
    pub(crate) fn normalize(mantissa: Integer, exponent: i128) -> Result<Dyadic, ArithmeticError> {
        if mantissa.is_zero() {
            return Ok(Dyadic::ZERO);
        }
        let shift = mantissa.trailing_zero_bits();
        let exponent = exponent + shift as i128;
        if exponent < i64::MIN as i128 || exponent > i64::MAX as i128 {
            return Err(ArithmeticError::ExponentOutOfRange);
        }
        Ok(Dyadic {
            mantissa: if shift == 0 {
                mantissa
            } else {
                mantissa.shift_right_toward_zero(shift)
            },
            exponent: exponent as i64,
        })
    }
}

impl Ord for Dyadic {
    /// Exact comparison. Only values whose top bits sit at the same position
    /// are aligned, so the cost is bounded by the mantissa lengths whatever
    /// the exponents.
    fn cmp(&self, other: &Dyadic) -> Ordering {
        let self_sign = self.signum();
        let other_sign = other.signum();
        if self_sign != other_sign {
            return self_sign.cmp(&other_sign);
        }
        if self_sign == 0 {
            return Ordering::Equal;
        }
        let by_magnitude = compare_magnitudes(self, other);
        if self_sign > 0 {
            by_magnitude
        } else {
            reverse(by_magnitude)
        }
    }
}

impl PartialOrd for Dyadic {
    fn partial_cmp(&self, other: &Dyadic) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// The opposite ordering (a plain match, which Aeneas translates).
pub(crate) fn reverse(ordering: Ordering) -> Ordering {
    match ordering {
        Ordering::Less => Ordering::Greater,
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => Ordering::Less,
    }
}

/// Compares `|left|` with `|right|`, both nonzero.
fn compare_magnitudes(left: &Dyadic, right: &Dyadic) -> Ordering {
    let left_top = left.top();
    let right_top = right.top();
    if left_top != right_top {
        return left_top.cmp(&right_top);
    }
    // Same top position: shift the one with the larger exponent down to the
    // other's exponent (by less than its own length).
    if left.exponent == right.exponent {
        return magnitude::compare(
            left.mantissa.words(&mut [0]),
            right.mantissa.words(&mut [0]),
        );
    }
    if left.exponent > right.exponent {
        let shift = (left.exponent as i128 - right.exponent as i128) as u64;
        magnitude::compare(
            left.mantissa.shift_left(shift).words(&mut [0]),
            right.mantissa.words(&mut [0]),
        )
    } else {
        let shift = (right.exponent as i128 - left.exponent as i128) as u64;
        magnitude::compare(
            left.mantissa.words(&mut [0]),
            right.mantissa.shift_left(shift).words(&mut [0]),
        )
    }
}
