//! Division with remainder: the Aeneas-targeted core.

use cedar_execution::Run;

use super::{ModularPolynomial, normalized_length};
use crate::PolynomialError;

impl ModularPolynomial {
    /// `(quotient, remainder)` with `self = quotient * divisor + remainder`
    /// and `deg remainder < deg divisor`. The divisor's leading coefficient
    /// must be invertible ([`PolynomialError::NotInvertible`] otherwise,
    /// possible only for a composite modulus).
    pub fn divide_with_remainder(
        &self,
        divisor: &ModularPolynomial,
        run: &Run,
    ) -> Result<(ModularPolynomial, ModularPolynomial), PolynomialError> {
        self.check_modulus(divisor)?;
        let modulus = self.modulus;
        let Some(divisor_degree) = divisor.degree() else {
            return Err(PolynomialError::DivisionByZero);
        };
        let Some(inverse) = modulus.inverse(divisor.leading_coefficient()) else {
            return Err(PolynomialError::NotInvertible);
        };
        let Some(degree) = self.degree() else {
            return Ok((self.clone(), self.clone()));
        };
        if degree < divisor_degree {
            return Ok((ModularPolynomial::zero(modulus), self.clone()));
        }
        let mut remainder = self.coefficients.clone();
        let mut quotient = vec![0u64; degree - divisor_degree + 1];
        let mut step = degree - divisor_degree + 1;
        while step > 0 {
            step -= 1;
            run.check()?;
            let top = remainder[step + divisor_degree];
            if top == 0 {
                continue;
            }
            let coefficient = modulus.multiply(top, inverse);
            let mut index = 0;
            while index <= divisor_degree {
                let product = modulus.multiply(coefficient, divisor.coefficients[index]);
                remainder[step + index] = modulus.subtract(remainder[step + index], product);
                index += 1;
            }
            quotient[step] = coefficient;
        }
        let length = normalized_length(&remainder);
        remainder.resize(length, 0);
        let quotient_length = normalized_length(&quotient);
        quotient.resize(quotient_length, 0);
        Ok((
            ModularPolynomial::from_normalized(modulus, quotient),
            ModularPolynomial::from_normalized(modulus, remainder),
        ))
    }

    /// `self / divisor` when the division is exact, otherwise
    /// [`PolynomialError::NotDivisible`].
    pub fn divide_exact(
        &self,
        divisor: &ModularPolynomial,
        run: &Run,
    ) -> Result<ModularPolynomial, PolynomialError> {
        let (quotient, remainder) = self.divide_with_remainder(divisor, run)?;
        if remainder.is_zero() {
            Ok(quotient)
        } else {
            Err(PolynomialError::NotDivisible)
        }
    }

    /// The monic associate: `self` divided by its leading coefficient. The
    /// zero polynomial stays zero.
    pub fn make_monic(&self) -> Result<ModularPolynomial, PolynomialError> {
        if self.is_zero() {
            return Ok(self.clone());
        }
        let Some(inverse) = self.modulus.inverse(self.leading_coefficient()) else {
            return Err(PolynomialError::NotInvertible);
        };
        Ok(self.scale(inverse))
    }
}
