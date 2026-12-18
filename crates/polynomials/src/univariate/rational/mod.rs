//! Dense univariate polynomials over the rationals.

mod arithmetic;
mod division;
mod integer_form;
mod rows;

use verin_arithmetic::{Integer, Rational};

use crate::IntegerPolynomial;

/// A polynomial in one variable with rational coefficients, stored densely
/// from the constant term up.
///
/// The form is unique (no trailing zero coefficients, and `Rational` is in
/// lowest terms), so derived equality and hashing are value equality and
/// hashing.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RationalPolynomial {
    coefficients: Vec<Rational>,
}

impl RationalPolynomial {
    /// The polynomial `Σ coefficients[i] x^i`; trailing zeros are dropped.
    pub fn new(coefficients: Vec<Rational>) -> RationalPolynomial {
        let mut coefficients = coefficients;
        let length = normalized_length(&coefficients);
        coefficients.resize(length, Rational::ZERO);
        RationalPolynomial { coefficients }
    }

    pub fn zero() -> RationalPolynomial {
        RationalPolynomial {
            coefficients: Vec::new(),
        }
    }

    pub fn constant(value: Rational) -> RationalPolynomial {
        RationalPolynomial::new(vec![value])
    }

    /// `x`.
    pub fn variable() -> RationalPolynomial {
        RationalPolynomial {
            coefficients: vec![Rational::ZERO, Rational::ONE],
        }
    }

    /// The same polynomial with rational coefficients.
    pub fn from_integer_polynomial(polynomial: &IntegerPolynomial) -> RationalPolynomial {
        let source = polynomial.coefficients();
        let mut coefficients = Vec::with_capacity(source.len());
        let mut index = 0;
        while index < source.len() {
            coefficients.push(Rational::from_integer(source[index].clone()));
            index += 1;
        }
        RationalPolynomial { coefficients }
    }

    /// Coefficients from the constant term up, with no trailing zeros.
    pub fn coefficients(&self) -> &[Rational] {
        &self.coefficients
    }

    /// The coefficient of `x^power` (zero beyond the degree).
    pub fn coefficient(&self, power: usize) -> Rational {
        if power < self.coefficients.len() {
            self.coefficients[power].clone()
        } else {
            Rational::ZERO
        }
    }

    pub fn is_zero(&self) -> bool {
        self.coefficients.is_empty()
    }

    /// `None` for the zero polynomial.
    pub fn degree(&self) -> Option<usize> {
        if self.coefficients.is_empty() {
            None
        } else {
            Some(self.coefficients.len() - 1)
        }
    }

    /// Zero for the zero polynomial.
    pub fn leading_coefficient(&self) -> Rational {
        if self.coefficients.is_empty() {
            Rational::ZERO
        } else {
            self.coefficients[self.coefficients.len() - 1].clone()
        }
    }

    /// Whether every coefficient is an integer.
    pub fn has_integer_coefficients(&self) -> bool {
        let mut index = 0;
        while index < self.coefficients.len() {
            if *self.coefficients[index].denominator() != Integer::ONE {
                return false;
            }
            index += 1;
        }
        true
    }

    pub(crate) fn from_normalized(coefficients: Vec<Rational>) -> RationalPolynomial {
        debug_assert_eq!(normalized_length(&coefficients), coefficients.len());
        RationalPolynomial { coefficients }
    }
}

pub(crate) fn normalized_length(coefficients: &[Rational]) -> usize {
    let mut length = coefficients.len();
    while length > 0 && coefficients[length - 1].is_zero() {
        length -= 1;
    }
    length
}
