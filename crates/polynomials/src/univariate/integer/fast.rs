//! Products and exact divisions of long polynomials by modular methods.
//!
//! [`IntegerPolynomial::multiply`] and [`IntegerPolynomial::divide_exact`]
//! are part of the model that is extracted and proved in Lean. They stay as
//! they are, and searches whose results are checked call these instead.

use verin_execution::{Interrupt, Run};

use super::{IntegerPolynomial, modular_division};
use crate::PolynomialError;
use crate::univariate::transform;

impl IntegerPolynomial {
    /// The product; long factors go through transforms modulo several
    /// primes when those are expected to be faster.
    #[doc(hidden)]
    pub fn multiply_fast(
        &self,
        other: &IntegerPolynomial,
        run: &Run,
    ) -> Result<IntegerPolynomial, Interrupt> {
        match transform::multiply_integers(&self.coefficients, &other.coefficients, run)? {
            Some(product) => Ok(IntegerPolynomial::new(product)),
            None => self.multiply(other, run),
        }
    }

    /// `self / divisor` when the division is exact, otherwise
    /// [`PolynomialError::NotDivisible`]; long operands are divided modulo
    /// several primes.
    #[doc(hidden)]
    pub fn divide_exact_fast(
        &self,
        divisor: &IntegerPolynomial,
        run: &Run,
    ) -> Result<IntegerPolynomial, PolynomialError> {
        match modular_division::divide_exact(self, divisor, run)? {
            Some(quotient) => Ok(quotient),
            None => self.divide_exact(divisor, run),
        }
    }
}
