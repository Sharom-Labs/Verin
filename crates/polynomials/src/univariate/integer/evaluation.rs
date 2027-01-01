//! Evaluation and differentiation.

use verin_arithmetic::Integer;
use verin_execution::{Interrupt, Run};

use super::IntegerPolynomial;

impl IntegerPolynomial {
    /// The value at `point`, by Horner's rule.
    pub fn evaluate(&self, point: &Integer, run: &Run) -> Result<Integer, Interrupt> {
        let mut value = Integer::ZERO;
        let mut index = self.coefficients.len();
        while index > 0 {
            index -= 1;
            run.check()?;
            value = value.multiply(point, run)?.add(&self.coefficients[index]);
        }
        Ok(value)
    }

    /// The derivative with respect to the variable.
    pub fn derivative(&self, run: &Run) -> Result<IntegerPolynomial, Interrupt> {
        if self.coefficients.len() <= 1 {
            return Ok(IntegerPolynomial::zero());
        }
        let mut result = Vec::with_capacity(self.coefficients.len() - 1);
        let mut index = 1;
        while index < self.coefficients.len() {
            let power = Integer::from_u64(index as u64);
            result.push(self.coefficients[index].multiply(&power, run)?);
            index += 1;
        }
        Ok(IntegerPolynomial::from_normalized(result))
    }
}
