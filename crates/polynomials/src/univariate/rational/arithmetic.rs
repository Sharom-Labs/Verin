//! Ring operations, evaluation, and differentiation: the Aeneas-targeted
//! core.

use cedar_arithmetic::Rational;
use cedar_execution::{Interrupt, Run};

use super::{RationalPolynomial, normalized_length};

/// Coefficient products between two cancellation checks.
const PRODUCTS_PER_CHECK: usize = 1024;

impl RationalPolynomial {
    pub fn add(
        &self,
        other: &RationalPolynomial,
        run: &Run,
    ) -> Result<RationalPolynomial, Interrupt> {
        let length = self.coefficients.len().max(other.coefficients.len());
        let mut result = Vec::with_capacity(length);
        let mut index = 0;
        while index < length {
            let value = if index < self.coefficients.len() && index < other.coefficients.len() {
                self.coefficients[index].add(&other.coefficients[index], run)?
            } else if index < self.coefficients.len() {
                self.coefficients[index].clone()
            } else {
                other.coefficients[index].clone()
            };
            result.push(value);
            index += 1;
        }
        Ok(RationalPolynomial::new(result))
    }

    pub fn subtract(
        &self,
        other: &RationalPolynomial,
        run: &Run,
    ) -> Result<RationalPolynomial, Interrupt> {
        let length = self.coefficients.len().max(other.coefficients.len());
        let mut result = Vec::with_capacity(length);
        let mut index = 0;
        while index < length {
            let value = if index < self.coefficients.len() && index < other.coefficients.len() {
                self.coefficients[index].subtract(&other.coefficients[index], run)?
            } else if index < self.coefficients.len() {
                self.coefficients[index].clone()
            } else {
                other.coefficients[index].negate()
            };
            result.push(value);
            index += 1;
        }
        Ok(RationalPolynomial::new(result))
    }

    pub fn negate(&self) -> RationalPolynomial {
        let mut result = Vec::with_capacity(self.coefficients.len());
        let mut index = 0;
        while index < self.coefficients.len() {
            result.push(self.coefficients[index].negate());
            index += 1;
        }
        RationalPolynomial::from_normalized(result)
    }

    /// The schoolbook product.
    pub fn multiply(
        &self,
        other: &RationalPolynomial,
        run: &Run,
    ) -> Result<RationalPolynomial, Interrupt> {
        let left = &self.coefficients;
        let right = &other.coefficients;
        if left.is_empty() || right.is_empty() {
            return Ok(RationalPolynomial::zero());
        }
        run.check()?;
        let mut result = vec![Rational::ZERO; left.len() + right.len() - 1];
        let mut since_check = 0;
        let mut i = 0;
        while i < left.len() {
            if !left[i].is_zero() {
                let mut j = 0;
                while j < right.len() {
                    let product = left[i].multiply(&right[j], run)?;
                    result[i + j] = result[i + j].add(&product, run)?;
                    j += 1;
                }
                since_check += right.len();
                if since_check >= PRODUCTS_PER_CHECK {
                    run.check()?;
                    since_check = 0;
                }
            }
            i += 1;
        }
        let length = normalized_length(&result);
        result.resize(length, Rational::ZERO);
        Ok(RationalPolynomial::from_normalized(result))
    }

    /// `self * factor`.
    pub fn scale(&self, factor: &Rational, run: &Run) -> Result<RationalPolynomial, Interrupt> {
        if factor.is_zero() {
            return Ok(RationalPolynomial::zero());
        }
        let mut result = Vec::with_capacity(self.coefficients.len());
        let mut index = 0;
        while index < self.coefficients.len() {
            result.push(self.coefficients[index].multiply(factor, run)?);
            index += 1;
        }
        Ok(RationalPolynomial::from_normalized(result))
    }

    /// The value at `point`, by Horner's rule.
    pub fn evaluate(&self, point: &Rational, run: &Run) -> Result<Rational, Interrupt> {
        let mut value = Rational::ZERO;
        let mut index = self.coefficients.len();
        while index > 0 {
            index -= 1;
            run.check()?;
            value = value
                .multiply(point, run)?
                .add(&self.coefficients[index], run)?;
        }
        Ok(value)
    }

    /// The derivative with respect to the variable.
    pub fn derivative(&self, run: &Run) -> Result<RationalPolynomial, Interrupt> {
        if self.coefficients.len() <= 1 {
            return Ok(RationalPolynomial::zero());
        }
        let mut result = Vec::with_capacity(self.coefficients.len() - 1);
        let mut index = 1;
        while index < self.coefficients.len() {
            let power = Rational::from_integer(cedar_arithmetic::Integer::from_u64(index as u64));
            result.push(self.coefficients[index].multiply(&power, run)?);
            index += 1;
        }
        Ok(RationalPolynomial::from_normalized(result))
    }
}
