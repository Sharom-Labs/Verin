//! Content and primitive part.

use cedar_arithmetic::Integer;
use cedar_execution::{Interrupt, Run};

use super::IntegerPolynomial;

impl IntegerPolynomial {
    /// The greatest common divisor of the coefficients, non-negative; zero
    /// for the zero polynomial.
    pub fn content(&self, run: &Run) -> Result<Integer, Interrupt> {
        let mut content = Integer::ZERO;
        let mut index = self.coefficients.len();
        while index > 0 {
            index -= 1;
            content = content.gcd(&self.coefficients[index], run)?;
            if content == Integer::ONE {
                break;
            }
        }
        Ok(content)
    }

    /// `self / content`, so `self = content * primitive part` with the sign
    /// kept in the primitive part. Zero for the zero polynomial.
    pub fn primitive_part(&self, run: &Run) -> Result<IntegerPolynomial, Interrupt> {
        let content = self.content(run)?;
        self.divide_coefficients(&content, run)
    }

    /// `self / divisor` coefficient by coefficient, for a divisor that
    /// divides every coefficient (the result is unchanged for 0 or 1).
    pub(crate) fn divide_coefficients(
        &self,
        divisor: &Integer,
        run: &Run,
    ) -> Result<IntegerPolynomial, Interrupt> {
        if divisor.is_zero() || *divisor == Integer::ONE {
            return Ok(self.clone());
        }
        let mut result = Vec::with_capacity(self.coefficients.len());
        let mut index = 0;
        while index < self.coefficients.len() {
            let (quotient, _) = match self.coefficients[index].divide_floor(divisor, run) {
                Ok(pair) => pair,
                Err(cedar_arithmetic::ArithmeticError::Interrupted(interrupt)) => {
                    return Err(interrupt);
                }
                Err(_) => (Integer::ZERO, Integer::ZERO),
            };
            result.push(quotient);
            index += 1;
        }
        Ok(IntegerPolynomial::new(result))
    }
}
