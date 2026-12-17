//! Correctly rounded binary floating point with MPFR semantics.

use std::cmp::Ordering;

use cedar_execution::Run;

use crate::{ArithmeticError, Dyadic, Integer, Rational, Rounding};

/// A correctly rounded result and how it compares with the exact result.
type Rounded = Result<(Float, Ordering), ArithmeticError>;

/// A binary floating-point number carrying its own precision, as an MPFR
/// value does: the value has at most `precision` significant bits.
///
/// Every operation names the precision of its result and a rounding
/// direction, and returns the exact result rounded once, with how it
/// compares with the exact result (`Equal` when exact; MPFR's ternary
/// value). There are no infinities, NaNs, or signed zeros: infinities are
/// not numbers in Cedar, and undefined operations are errors.
#[derive(Clone, Debug)]
pub struct Float {
    value: Dyadic,
    precision: u64,
}

impl Float {
    /// `value` rounded to `precision` bits.
    pub fn new(value: &Dyadic, precision: u64, rounding: Rounding) -> Rounded {
        let (value, direction) = value.round(precision, rounding)?;
        Ok((Float { value, precision }, direction))
    }

    /// The integer rounded to `precision` bits.
    pub fn from_integer(value: &Integer, precision: u64, rounding: Rounding) -> Rounded {
        Float::new(&Dyadic::from_integer(value), precision, rounding)
    }

    /// The rational rounded to `precision` bits. Cancellable.
    pub fn from_rational(
        value: &Rational,
        precision: u64,
        rounding: Rounding,
        run: &Run,
    ) -> Rounded {
        let rounded = Dyadic::from_rational(value, precision, rounding, run)?;
        Ok(wrap(rounded, precision))
    }

    /// The exact value.
    pub fn value(&self) -> &Dyadic {
        &self.value
    }

    /// Significant bits; the value has at most this many.
    pub fn precision(&self) -> u64 {
        self.precision
    }

    /// The same value rounded to another precision.
    pub fn round(&self, precision: u64, rounding: Rounding) -> Rounded {
        Float::new(&self.value, precision, rounding)
    }

    pub fn add(&self, other: &Float, precision: u64, rounding: Rounding) -> Rounded {
        let rounded = self.value.add_rounded(&other.value, precision, rounding)?;
        Ok(wrap(rounded, precision))
    }

    pub fn subtract(&self, other: &Float, precision: u64, rounding: Rounding) -> Rounded {
        let rounded = self
            .value
            .subtract_rounded(&other.value, precision, rounding)?;
        Ok(wrap(rounded, precision))
    }

    /// Cancellable.
    pub fn multiply(
        &self,
        other: &Float,
        precision: u64,
        rounding: Rounding,
        run: &Run,
    ) -> Rounded {
        let rounded = self
            .value
            .multiply_rounded(&other.value, precision, rounding, run)?;
        Ok(wrap(rounded, precision))
    }

    /// Dividing by zero is an error. Cancellable.
    pub fn divide(&self, other: &Float, precision: u64, rounding: Rounding, run: &Run) -> Rounded {
        let rounded = self
            .value
            .divide_rounded(&other.value, precision, rounding, run)?;
        Ok(wrap(rounded, precision))
    }

    /// The square root of a negative value is an error. Cancellable.
    pub fn square_root(&self, precision: u64, rounding: Rounding, run: &Run) -> Rounded {
        let rounded = self.value.square_root_rounded(precision, rounding, run)?;
        Ok(wrap(rounded, precision))
    }
}

fn wrap(rounded: (Dyadic, Ordering), precision: u64) -> (Float, Ordering) {
    let (value, direction) = rounded;
    (Float { value, precision }, direction)
}
