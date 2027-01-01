//! Ring operations, evaluation, and differentiation: the Aeneas-targeted
//! core.

use verin_execution::Run;

use super::{ModularPolynomial, fast, normalized_length};
use crate::PolynomialError;
use crate::univariate::transform;

/// Coefficient products between two cancellation checks.
const PRODUCTS_PER_CHECK: usize = 1 << 16;

impl ModularPolynomial {
    pub fn add(&self, other: &ModularPolynomial) -> Result<ModularPolynomial, PolynomialError> {
        self.check_modulus(other)?;
        let modulus = self.modulus;
        let length = self.coefficients.len().max(other.coefficients.len());
        let mut result = Vec::with_capacity(length);
        let mut index = 0;
        while index < length {
            result.push(modulus.add(self.coefficient(index), other.coefficient(index)));
            index += 1;
        }
        let length = normalized_length(&result);
        result.resize(length, 0);
        Ok(ModularPolynomial::from_normalized(modulus, result))
    }

    pub fn subtract(
        &self,
        other: &ModularPolynomial,
    ) -> Result<ModularPolynomial, PolynomialError> {
        self.check_modulus(other)?;
        let modulus = self.modulus;
        let length = self.coefficients.len().max(other.coefficients.len());
        let mut result = Vec::with_capacity(length);
        let mut index = 0;
        while index < length {
            result.push(modulus.subtract(self.coefficient(index), other.coefficient(index)));
            index += 1;
        }
        let length = normalized_length(&result);
        result.resize(length, 0);
        Ok(ModularPolynomial::from_normalized(modulus, result))
    }

    pub fn negate(&self) -> ModularPolynomial {
        let mut result = Vec::with_capacity(self.coefficients.len());
        let mut index = 0;
        while index < self.coefficients.len() {
            result.push(self.modulus.negate(self.coefficients[index]));
            index += 1;
        }
        ModularPolynomial::from_normalized(self.modulus, result)
    }

    /// The product; long factors go through number-theoretic transforms.
    pub fn multiply(
        &self,
        other: &ModularPolynomial,
        run: &Run,
    ) -> Result<ModularPolynomial, PolynomialError> {
        self.check_modulus(other)?;
        let shorter = self.coefficients.len().min(other.coefficients.len());
        let longer = self.coefficients.len().max(other.coefficients.len());
        if transform::prefers_residues(shorter, longer, self.modulus.value()) {
            return fast::product(self, other, run);
        }
        self.multiply_schoolbook(other, run)
    }

    /// The product by the schoolbook method, always. Each output
    /// coefficient accumulates exact 128-bit products and reduces only when
    /// the sum would overflow.
    pub fn multiply_schoolbook(
        &self,
        other: &ModularPolynomial,
        run: &Run,
    ) -> Result<ModularPolynomial, PolynomialError> {
        self.check_modulus(other)?;
        let left = &self.coefficients;
        let right = &other.coefficients;
        if left.is_empty() || right.is_empty() {
            return Ok(ModularPolynomial::zero(self.modulus));
        }
        run.check()?;
        let modulus = self.modulus.value() as u128;
        let length = left.len() + right.len() - 1;
        let mut result = Vec::with_capacity(length);
        let mut since_check = 0;
        let mut k = 0;
        while k < length {
            // i runs over max(0, k - |right| + 1) ..= min(k, |left| - 1).
            let mut i = if k + 1 > right.len() {
                k + 1 - right.len()
            } else {
                0
            };
            let last = if k < left.len() { k } else { left.len() - 1 };
            let mut sum: u128 = 0;
            while i <= last {
                let product = left[i] as u128 * right[k - i] as u128;
                if sum > u128::MAX - product {
                    sum %= modulus;
                }
                sum += product;
                i += 1;
                since_check += 1;
            }
            result.push((sum % modulus) as u64);
            if since_check >= PRODUCTS_PER_CHECK {
                run.check()?;
                since_check = 0;
            }
            k += 1;
        }
        let length = normalized_length(&result);
        result.resize(length, 0);
        Ok(ModularPolynomial::from_normalized(self.modulus, result))
    }

    /// `self * factor` for a residue `factor`.
    pub fn scale(&self, factor: u64) -> ModularPolynomial {
        let factor = self.modulus.reduce(factor);
        let mut result = Vec::with_capacity(self.coefficients.len());
        let mut index = 0;
        while index < self.coefficients.len() {
            result.push(self.modulus.multiply(self.coefficients[index], factor));
            index += 1;
        }
        let length = normalized_length(&result);
        result.resize(length, 0);
        ModularPolynomial::from_normalized(self.modulus, result)
    }

    /// `self * x^power`.
    pub fn shift(&self, power: usize) -> ModularPolynomial {
        if self.is_zero() {
            return self.clone();
        }
        let mut result = Vec::with_capacity(self.coefficients.len() + power);
        result.resize(power, 0);
        result.extend_from_slice(&self.coefficients);
        ModularPolynomial::from_normalized(self.modulus, result)
    }

    /// The value at the residue `point`, by Horner's rule.
    pub fn evaluate(&self, point: u64) -> u64 {
        let point = self.modulus.reduce(point);
        let mut value = 0;
        let mut index = self.coefficients.len();
        while index > 0 {
            index -= 1;
            value = self.modulus.add(
                self.modulus.multiply(value, point),
                self.coefficients[index],
            );
        }
        value
    }

    /// The derivative with respect to the variable.
    pub fn derivative(&self) -> ModularPolynomial {
        if self.coefficients.len() <= 1 {
            return ModularPolynomial::zero(self.modulus);
        }
        let mut result = Vec::with_capacity(self.coefficients.len() - 1);
        let mut index = 1;
        while index < self.coefficients.len() {
            let power = self.modulus.reduce(index as u64);
            result.push(self.modulus.multiply(self.coefficients[index], power));
            index += 1;
        }
        let length = normalized_length(&result);
        result.resize(length, 0);
        ModularPolynomial::from_normalized(self.modulus, result)
    }

    pub(crate) fn check_modulus(&self, other: &ModularPolynomial) -> Result<(), PolynomialError> {
        if self.modulus == other.modulus {
            Ok(())
        } else {
            Err(PolynomialError::DifferentModuli)
        }
    }
}
