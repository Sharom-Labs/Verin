//! Dense univariate polynomials over the integers modulo `m`.

mod arithmetic;
mod division;
mod fast;
mod gcd;
mod word;

use verin_arithmetic::Integer;
use verin_number_theory::{Modulus, remainder_u64};

use crate::IntegerPolynomial;

/// A polynomial in one variable with coefficients in Z/mZ, stored densely
/// from the constant term up as residues in `0..m`.
///
/// The form is unique (reduced residues, no trailing zeros), so derived
/// equality and hashing are value equality and hashing; polynomials with
/// different moduli are never equal. Division and gcd need invertible
/// leading coefficients, which a prime modulus guarantees.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ModularPolynomial {
    modulus: Modulus,
    coefficients: Vec<u64>,
}

impl ModularPolynomial {
    /// Reduces each coefficient and drops trailing zeros.
    pub fn new(modulus: Modulus, coefficients: Vec<u64>) -> ModularPolynomial {
        let mut coefficients = coefficients;
        let mut index = 0;
        while index < coefficients.len() {
            coefficients[index] = modulus.reduce(coefficients[index]);
            index += 1;
        }
        let length = normalized_length(&coefficients);
        coefficients.resize(length, 0);
        ModularPolynomial {
            modulus,
            coefficients,
        }
    }

    pub fn zero(modulus: Modulus) -> ModularPolynomial {
        ModularPolynomial {
            modulus,
            coefficients: Vec::new(),
        }
    }

    pub fn constant(modulus: Modulus, value: u64) -> ModularPolynomial {
        ModularPolynomial::new(modulus, vec![value])
    }

    /// `x`.
    pub fn variable(modulus: Modulus) -> ModularPolynomial {
        ModularPolynomial::new(modulus, vec![0, 1])
    }

    /// The image of an integer polynomial.
    pub fn from_integer_polynomial(
        polynomial: &IntegerPolynomial,
        modulus: Modulus,
    ) -> ModularPolynomial {
        let source = polynomial.coefficients();
        let mut coefficients = Vec::with_capacity(source.len());
        let mut index = 0;
        while index < source.len() {
            coefficients.push(remainder_u64(&source[index], modulus.value()));
            index += 1;
        }
        let length = normalized_length(&coefficients);
        coefficients.resize(length, 0);
        ModularPolynomial {
            modulus,
            coefficients,
        }
    }

    /// The integer polynomial whose coefficients are the symmetric
    /// representatives in `(-m/2, m/2]`.
    pub fn to_symmetric_integer_polynomial(&self) -> IntegerPolynomial {
        let half = self.modulus.value() / 2;
        let mut coefficients = Vec::with_capacity(self.coefficients.len());
        let mut index = 0;
        while index < self.coefficients.len() {
            let value = self.coefficients[index];
            if value > half {
                let negative = self.modulus.value() - value;
                coefficients.push(Integer::from_u64(negative).negate());
            } else {
                coefficients.push(Integer::from_u64(value));
            }
            index += 1;
        }
        IntegerPolynomial::new(coefficients)
    }

    pub fn modulus(&self) -> Modulus {
        self.modulus
    }

    /// Residues from the constant term up, with no trailing zeros.
    pub fn coefficients(&self) -> &[u64] {
        &self.coefficients
    }

    /// The coefficient of `x^power` (zero beyond the degree).
    pub fn coefficient(&self, power: usize) -> u64 {
        if power < self.coefficients.len() {
            self.coefficients[power]
        } else {
            0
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
    pub fn leading_coefficient(&self) -> u64 {
        if self.coefficients.is_empty() {
            0
        } else {
            self.coefficients[self.coefficients.len() - 1]
        }
    }

    /// Takes reduced coefficients already in normal form.
    pub(crate) fn from_normalized(modulus: Modulus, coefficients: Vec<u64>) -> ModularPolynomial {
        debug_assert_eq!(normalized_length(&coefficients), coefficients.len());
        ModularPolynomial {
            modulus,
            coefficients,
        }
    }
}

pub(crate) fn normalized_length(coefficients: &[u64]) -> usize {
    let mut length = coefficients.len();
    while length > 0 && coefficients[length - 1] == 0 {
        length -= 1;
    }
    length
}
