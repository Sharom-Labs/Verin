//! Ring operations: the Aeneas-targeted core.

use verin_arithmetic::Integer;
use verin_execution::{Interrupt, Run};

use super::rows::add_scaled_row;
use super::{IntegerPolynomial, kronecker, normalized_length};
use crate::univariate::transform;

/// Coefficient products between two cancellation checks.
const PRODUCTS_PER_CHECK: usize = 4096;

/// From this many coefficients in the shorter factor, multiplication packs
/// both factors into single integers (Kronecker substitution).
const KRONECKER_THRESHOLD: usize = 16;

impl IntegerPolynomial {
    pub fn add(&self, other: &IntegerPolynomial) -> IntegerPolynomial {
        IntegerPolynomial::new(add_coefficients(&self.coefficients, &other.coefficients))
    }

    pub fn subtract(&self, other: &IntegerPolynomial) -> IntegerPolynomial {
        IntegerPolynomial::new(subtract_coefficients(
            &self.coefficients,
            &other.coefficients,
        ))
    }

    pub fn negate(&self) -> IntegerPolynomial {
        let mut result = Vec::with_capacity(self.coefficients.len());
        let mut index = 0;
        while index < self.coefficients.len() {
            result.push(self.coefficients[index].negate());
            index += 1;
        }
        IntegerPolynomial::from_normalized(result)
    }

    /// The product; large factors go through transforms modulo several
    /// primes or Kronecker substitution.
    pub fn multiply(
        &self,
        other: &IntegerPolynomial,
        run: &Run,
    ) -> Result<IntegerPolynomial, Interrupt> {
        let shorter = self.coefficients.len().min(other.coefficients.len());
        if shorter >= KRONECKER_THRESHOLD {
            if let Some(product) =
                transform::multiply_integers(&self.coefficients, &other.coefficients, run)?
            {
                return Ok(IntegerPolynomial::new(product));
            }
            return kronecker::multiply(&self.coefficients, &other.coefficients, run)
                .map(IntegerPolynomial::new);
        }
        self.multiply_schoolbook(other, run)
    }

    /// The product by the schoolbook method, always.
    pub fn multiply_schoolbook(
        &self,
        other: &IntegerPolynomial,
        run: &Run,
    ) -> Result<IntegerPolynomial, Interrupt> {
        Ok(IntegerPolynomial::new(multiply_coefficients(
            &self.coefficients,
            &other.coefficients,
            run,
        )?))
    }

    /// `self * factor`.
    pub fn scale(&self, factor: &Integer, run: &Run) -> Result<IntegerPolynomial, Interrupt> {
        if factor.is_zero() {
            return Ok(IntegerPolynomial::zero());
        }
        let mut result = Vec::with_capacity(self.coefficients.len());
        let mut index = 0;
        while index < self.coefficients.len() {
            result.push(self.coefficients[index].multiply(factor, run)?);
            index += 1;
        }
        Ok(IntegerPolynomial::from_normalized(result))
    }

    /// `self * x^power`.
    pub fn shift(&self, power: usize) -> IntegerPolynomial {
        if self.is_zero() {
            return IntegerPolynomial::zero();
        }
        let mut result = Vec::with_capacity(self.coefficients.len() + power);
        result.resize(power, Integer::ZERO);
        result.extend_from_slice(&self.coefficients);
        IntegerPolynomial::from_normalized(result)
    }

    /// `self^exponent` by repeated squaring; `p^0` is 1.
    pub fn power(&self, exponent: u32, run: &Run) -> Result<IntegerPolynomial, Interrupt> {
        let mut result = IntegerPolynomial::constant(Integer::ONE);
        let mut square = self.clone();
        let mut remaining = exponent;
        while remaining > 0 {
            if remaining % 2 == 1 {
                result = result.multiply(&square, run)?;
            }
            remaining /= 2;
            if remaining > 0 {
                square = square.multiply(&square, run)?;
            }
        }
        Ok(result)
    }
}

/// Coefficient-wise sum, not normalized.
pub(crate) fn add_coefficients(left: &[Integer], right: &[Integer]) -> Vec<Integer> {
    let length = left.len().max(right.len());
    let mut result = Vec::with_capacity(length);
    let mut index = 0;
    while index < length {
        let value = if index < left.len() && index < right.len() {
            left[index].add(&right[index])
        } else if index < left.len() {
            left[index].clone()
        } else {
            right[index].clone()
        };
        result.push(value);
        index += 1;
    }
    result
}

/// Coefficient-wise difference, not normalized.
pub(crate) fn subtract_coefficients(left: &[Integer], right: &[Integer]) -> Vec<Integer> {
    let length = left.len().max(right.len());
    let mut result = Vec::with_capacity(length);
    let mut index = 0;
    while index < length {
        let value = if index < left.len() && index < right.len() {
            left[index].subtract(&right[index])
        } else if index < left.len() {
            left[index].clone()
        } else {
            right[index].negate()
        };
        result.push(value);
        index += 1;
    }
    result
}

/// Schoolbook product of two coefficient lists (normalized if both are).
pub(crate) fn multiply_coefficients(
    left: &[Integer],
    right: &[Integer],
    run: &Run,
) -> Result<Vec<Integer>, Interrupt> {
    if left.is_empty() || right.is_empty() {
        return Ok(Vec::new());
    }
    run.check()?;
    let mut result = vec![Integer::ZERO; left.len() + right.len() - 1];
    let mut since_check = 0;
    let mut i = 0;
    while i < left.len() {
        if !left[i].is_zero() {
            add_scaled_row(&mut result, i, &left[i], right, run)?;
            since_check += right.len();
            if since_check >= PRODUCTS_PER_CHECK {
                run.check()?;
                since_check = 0;
            }
        }
        i += 1;
    }
    let length = normalized_length(&result);
    result.resize(length, Integer::ZERO);
    Ok(result)
}
