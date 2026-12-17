//! Correctly rounded operations: each result is the exact result rounded
//! once to `precision` significant bits, returned with how it compares with
//! the exact result (`Equal` when exact), as MPFR's ternary value does.
//!
//! No operation builds a value much longer than its inputs plus
//! `precision`: far-apart addends are reduced to a sticky bit, and
//! quotients and roots are computed to `precision + 2` bits plus a
//! remainder flag.

use std::cmp::Ordering;

use cedar_execution::Run;

use super::{Dyadic, Scaled};
use crate::{ArithmeticError, Integer, Rational, Rounding};

/// A rounded result and its direction from the exact result.
type Rounded = Result<(Dyadic, Ordering), ArithmeticError>;

impl Dyadic {
    /// `self + other`, correctly rounded.
    pub fn add_rounded(&self, other: &Dyadic, precision: u64, rounding: Rounding) -> Rounded {
        if precision == 0 {
            return Err(ArithmeticError::ZeroPrecision);
        }
        if self.is_zero() {
            return other.round(precision, rounding);
        }
        if other.is_zero() {
            return self.round(precision, rounding);
        }
        let (larger, smaller) = if self.top() >= other.top() {
            (self, other)
        } else {
            (other, self)
        };
        // Rounding boundaries of the sum (representable values and
        // midpoints at `precision` bits, in the larger operand's binade or
        // the one below) are multiples of 2^grid. If the smaller operand
        // lies below both 2^grid and the larger operand's lowest set bit,
        // the sum stays strictly between two consecutive multiples of
        // 2^floor, so any other value of the same sign below 2^floor rounds
        // the same way: the smaller operand becomes a sticky bit.
        let grid = larger.top() - precision as i128 - 2;
        let floor = if (larger.exponent() as i128) < grid {
            larger.exponent() as i128
        } else {
            grid
        };
        let smaller = if smaller.top() <= floor {
            let unit = if smaller.is_negative() {
                Integer::from_i64(-1)
            } else {
                Integer::ONE
            };
            Scaled {
                mantissa: unit,
                exponent: floor - 1,
            }
        } else {
            Scaled::of(smaller)
        };
        Scaled::of(larger)
            .add(&smaller)
            .round(false, precision, rounding)
    }

    /// `self - other`, correctly rounded.
    pub fn subtract_rounded(&self, other: &Dyadic, precision: u64, rounding: Rounding) -> Rounded {
        self.add_rounded(&other.negate(), precision, rounding)
    }

    /// `self * other`, correctly rounded. Cancellable.
    pub fn multiply_rounded(
        &self,
        other: &Dyadic,
        precision: u64,
        rounding: Rounding,
        run: &Run,
    ) -> Rounded {
        if precision == 0 {
            return Err(ArithmeticError::ZeroPrecision);
        }
        let product = Scaled {
            mantissa: self.mantissa().multiply(other.mantissa(), run)?,
            exponent: self.exponent() as i128 + other.exponent() as i128,
        };
        product.round(false, precision, rounding)
    }

    /// `self / other`, correctly rounded; dividing by zero is an error.
    /// Cancellable.
    pub fn divide_rounded(
        &self,
        other: &Dyadic,
        precision: u64,
        rounding: Rounding,
        run: &Run,
    ) -> Rounded {
        if precision == 0 {
            return Err(ArithmeticError::ZeroPrecision);
        }
        if other.is_zero() {
            return Err(ArithmeticError::DivisionByZero);
        }
        if self.is_zero() {
            return Ok((Dyadic::ZERO, Ordering::Equal));
        }
        let negative = self.is_negative() != other.is_negative();
        let quotient = divide_magnitudes(
            &self.mantissa().abs(),
            self.exponent() as i128,
            &other.mantissa().abs(),
            other.exponent() as i128,
            negative,
            precision,
            run,
        )?;
        quotient.0.round(quotient.1, precision, rounding)
    }

    /// The square root, correctly rounded; a negative value is an error.
    /// Cancellable.
    pub fn square_root_rounded(&self, precision: u64, rounding: Rounding, run: &Run) -> Rounded {
        if precision == 0 {
            return Err(ArithmeticError::ZeroPrecision);
        }
        if self.is_negative() {
            return Err(ArithmeticError::SquareRootOfNegative);
        }
        if self.is_zero() {
            return Ok((Dyadic::ZERO, Ordering::Equal));
        }
        // Make the exponent even, then scale by an even power of two so the
        // radicand has at least 2 (precision + 2) bits: the root then has at
        // least precision + 2.
        let mut radicand = self.mantissa().clone();
        let mut exponent = self.exponent() as i128;
        if exponent % 2 != 0 {
            radicand = radicand.shift_left(1);
            exponent -= 1;
        }
        let wanted = 2 * precision as i128 + 4;
        let length = radicand.bit_length() as i128;
        let mut scale: i128 = 0;
        if length < wanted {
            scale = (wanted - length + 1) / 2;
        }
        if length + 2 * scale > u64::MAX as i128 {
            return Err(ArithmeticError::ExponentOutOfRange);
        }
        radicand = radicand.shift_left((2 * scale) as u64);
        let (root, exact) = radicand.floor_square_root(run)?;
        let scaled = Scaled {
            mantissa: root,
            exponent: (exponent - 2 * scale) / 2,
        };
        scaled.round(!exact, precision, rounding)
    }

    /// The rational correctly rounded to `precision` bits. Cancellable.
    pub fn from_rational(
        value: &Rational,
        precision: u64,
        rounding: Rounding,
        run: &Run,
    ) -> Rounded {
        if precision == 0 {
            return Err(ArithmeticError::ZeroPrecision);
        }
        if value.is_integer() {
            return Dyadic::from_integer(value.numerator()).round(precision, rounding);
        }
        let quotient = divide_magnitudes(
            &value.numerator().abs(),
            0,
            value.denominator(),
            0,
            value.signum() < 0,
            precision,
            run,
        )?;
        quotient.0.round(quotient.1, precision, rounding)
    }
}

/// `±(dividend 2^dividend_exponent) / (divisor 2^divisor_exponent)` for
/// positive magnitudes, as a truncated quotient of at least `precision + 2`
/// bits and whether a remainder was dropped (the sticky flag).
fn divide_magnitudes(
    dividend: &Integer,
    dividend_exponent: i128,
    divisor: &Integer,
    divisor_exponent: i128,
    negative: bool,
    precision: u64,
    run: &Run,
) -> Result<(Scaled, bool), ArithmeticError> {
    // With dividend_length >= divisor_length + precision + 2 the quotient
    // is at least 2^(precision + 1).
    let wanted = divisor.bit_length() as i128 + precision as i128 + 2;
    let length = dividend.bit_length() as i128;
    let mut shift: i128 = 0;
    if length < wanted {
        shift = wanted - length;
    }
    // Both the shift and the resulting bit length must fit. Narrowing
    // first can discard the entire high part and yield a false exact result.
    if length + shift > u64::MAX as i128 {
        return Err(ArithmeticError::ExponentOutOfRange);
    }
    let numerator = dividend.shift_left(shift as u64);
    let (quotient, remainder) = numerator.divide_floor(divisor, run)?;
    let mantissa = if negative {
        quotient.negate()
    } else {
        quotient
    };
    Ok((
        Scaled {
            mantissa,
            exponent: dividend_exponent - divisor_exponent - shift,
        },
        !remainder.is_zero(),
    ))
}
