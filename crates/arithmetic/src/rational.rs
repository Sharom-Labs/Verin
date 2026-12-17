use std::cmp::Ordering;

use cedar_execution::{Interrupt, Run};

use crate::Integer;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DivisionByZero;

/// A rational number in lowest terms with a positive denominator.
///
/// Because the form is unique, derived equality and hashing are value
/// equality and hashing.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Rational {
    numerator: Integer,
    denominator: Integer,
}

impl Rational {
    pub fn from_integer(value: Integer) -> Rational {
        Rational { numerator: value, denominator: Integer::ONE }
    }

    /// Reduces to lowest terms.
    pub fn new(numerator: Integer, denominator: Integer, run: &Run) -> Result<Result<Rational, DivisionByZero>, Interrupt> {
        todo!("{numerator:?} {denominator:?} {run:?}")
    }

    pub fn numerator(&self) -> &Integer {
        &self.numerator
    }

    pub fn denominator(&self) -> &Integer {
        &self.denominator
    }

    pub fn is_integer(&self) -> bool {
        self.denominator == Integer::ONE
    }

    pub fn add(&self, other: &Rational, run: &Run) -> Result<Rational, Interrupt> {
        todo!("{other:?} {run:?}")
    }

    pub fn multiply(&self, other: &Rational, run: &Run) -> Result<Rational, Interrupt> {
        todo!("{other:?} {run:?}")
    }

    pub fn negate(&self) -> Rational {
        todo!()
    }

    pub fn reciprocal(&self, run: &Run) -> Result<Result<Rational, DivisionByZero>, Interrupt> {
        todo!("{run:?}")
    }

    /// Integer powers, including negative ones.
    pub fn power(&self, exponent: i64, run: &Run) -> Result<Result<Rational, DivisionByZero>, Interrupt> {
        todo!("{exponent} {run:?}")
    }
}

impl Ord for Rational {
    fn cmp(&self, other: &Rational) -> Ordering {
        todo!("{other:?}")
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, other: &Rational) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
