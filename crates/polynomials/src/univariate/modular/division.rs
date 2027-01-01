//! Division with remainder: the Aeneas-targeted core.

use verin_execution::Run;

use super::{ModularPolynomial, fast, normalized_length, word};
use crate::PolynomialError;

/// Rows from this length on repay a two-word division to precompute the
/// quotient of each step's factor.
const WORD_ROW: usize = 4;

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
        if divisor_degree == 0 {
            return Ok((self.scale(inverse), ModularPolynomial::zero(modulus)));
        }
        if (64..=4096).contains(&(degree + 1)) && modulus.value() <= 61 {
            return self.divide_delayed(divisor, divisor_degree, inverse, run);
        }
        if divisor_degree >= WORD_ROW {
            if let Some(answer) = fast::divide(self, divisor, run)? {
                return Ok(answer);
            }
            if modulus.value() < word::MAXIMUM_MODULUS {
                return word::divide(self, divisor, inverse, run);
            }
        }
        let mut remainder = self.coefficients.clone();
        let mut quotient = vec![0u64; degree - divisor_degree + 1];
        let row = &divisor.coefficients[..divisor_degree];
        for (step, slot) in quotient.iter_mut().enumerate().rev() {
            run.check()?;
            let top = remainder.pop().expect("one entry for each step");
            if top == 0 {
                continue;
            }
            let coefficient = modulus.multiply(top, inverse);
            for (entry, &value) in remainder[step..].iter_mut().zip(row) {
                *entry = modulus.subtract(*entry, modulus.multiply(coefficient, value));
            }
            *slot = coefficient;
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

    // At most 4096 products smaller than 61² contribute to a slot. Pop
    // each leading slot when it is reduced; reduce the final remainder
    // after all the quotient coefficients are known.
    fn divide_delayed(
        &self,
        divisor: &ModularPolynomial,
        divisor_degree: usize,
        inverse: u64,
        run: &Run,
    ) -> Result<(Self, Self), PolynomialError> {
        let modulus = self.modulus;
        let word = modulus.value() as u32;
        let inverse = inverse as u32;
        let mut remainder: Vec<_> = self.coefficients.iter().map(|&c| c as u32).collect();
        let divisor: Vec<_> = divisor.coefficients[..divisor_degree]
            .iter()
            .map(|&c| c as u32)
            .collect();
        let mut quotient = vec![0; remainder.len() - divisor_degree];
        for (step, coefficient) in quotient.iter_mut().enumerate().rev() {
            run.check()?;
            let top = remainder.pop().expect("nonempty dividend") % word;
            *coefficient = u64::from(top * inverse % word);
            if *coefficient != 0 {
                let scale = word - *coefficient as u32;
                for (slot, &c) in remainder[step..].iter_mut().zip(&divisor) {
                    *slot += scale * c;
                }
            }
        }
        let remainder = remainder.into_iter().map(|c| u64::from(c % word)).collect();
        Ok((Self::new(modulus, quotient), Self::new(modulus, remainder)))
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
