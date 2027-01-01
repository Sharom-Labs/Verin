//! Dense univariate polynomials over the integers.

mod arithmetic;
mod content;
mod division;
mod evaluation;
mod fast;
mod gcd;
mod kronecker;
mod modular_division;
mod packed_gcd;
mod rows;
mod square_free;

use verin_arithmetic::Integer;

/// A polynomial in one variable with integer coefficients, stored densely
/// from the constant term up.
///
/// The form is unique: no trailing zero coefficients, so the zero
/// polynomial has no coefficients and derived equality and hashing are
/// value equality and hashing.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct IntegerPolynomial {
    coefficients: Vec<Integer>,
}

impl IntegerPolynomial {
    /// The polynomial `Σ coefficients[i] x^i`; trailing zeros are dropped.
    pub fn new(coefficients: Vec<Integer>) -> IntegerPolynomial {
        let mut coefficients = coefficients;
        let length = normalized_length(&coefficients);
        // `resize` (not `truncate`) is what Aeneas models.
        coefficients.resize(length, Integer::ZERO);
        IntegerPolynomial { coefficients }
    }

    /// Builds from small coefficients, constant term first.
    pub fn from_i64s(coefficients: &[i64]) -> IntegerPolynomial {
        let mut values = Vec::with_capacity(coefficients.len());
        let mut index = 0;
        while index < coefficients.len() {
            values.push(Integer::from_i64(coefficients[index]));
            index += 1;
        }
        IntegerPolynomial::new(values)
    }

    pub fn zero() -> IntegerPolynomial {
        IntegerPolynomial {
            coefficients: Vec::new(),
        }
    }

    pub fn constant(value: Integer) -> IntegerPolynomial {
        IntegerPolynomial::new(vec![value])
    }

    /// `x`.
    pub fn variable() -> IntegerPolynomial {
        IntegerPolynomial {
            coefficients: vec![Integer::ZERO, Integer::ONE],
        }
    }

    /// Coefficients from the constant term up, with no trailing zeros.
    pub fn coefficients(&self) -> &[Integer] {
        &self.coefficients
    }

    /// The coefficient of `x^power` (zero beyond the degree).
    pub fn coefficient(&self, power: usize) -> Integer {
        if power < self.coefficients.len() {
            self.coefficients[power].clone()
        } else {
            Integer::ZERO
        }
    }

    pub fn is_zero(&self) -> bool {
        self.coefficients.is_empty()
    }

    /// `None` for the zero polynomial, whose degree is not a number.
    pub fn degree(&self) -> Option<usize> {
        if self.coefficients.is_empty() {
            None
        } else {
            Some(self.coefficients.len() - 1)
        }
    }

    /// Zero for the zero polynomial.
    pub fn leading_coefficient(&self) -> Integer {
        if self.coefficients.is_empty() {
            Integer::ZERO
        } else {
            self.coefficients[self.coefficients.len() - 1].clone()
        }
    }

    /// Takes coefficients already in normal form.
    pub(crate) fn from_normalized(coefficients: Vec<Integer>) -> IntegerPolynomial {
        debug_assert_eq!(normalized_length(&coefficients), coefficients.len());
        IntegerPolynomial { coefficients }
    }
}

/// The length without trailing zeros.
pub(crate) fn normalized_length(coefficients: &[Integer]) -> usize {
    let mut length = coefficients.len();
    while length > 0 && coefficients[length - 1].is_zero() {
        length -= 1;
    }
    length
}
