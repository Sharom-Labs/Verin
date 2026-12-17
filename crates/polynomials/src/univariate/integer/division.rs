//! Division: the Aeneas-targeted core.

use cedar_arithmetic::Integer;
use cedar_execution::Run;

use super::{IntegerPolynomial, normalized_length};
use crate::PolynomialError;

impl IntegerPolynomial {
    /// `(quotient, remainder)` with `self = quotient * divisor + remainder`
    /// and `deg remainder < deg divisor`, when every quotient coefficient is
    /// an integer (always when the divisor's leading coefficient is ±1);
    /// otherwise [`PolynomialError::NotDivisible`]. See
    /// [`IntegerPolynomial::pseudo_divide`] for the general case.
    pub fn divide_with_remainder(
        &self,
        divisor: &IntegerPolynomial,
        run: &Run,
    ) -> Result<(IntegerPolynomial, IntegerPolynomial), PolynomialError> {
        long_division(self, divisor, false, run)
    }

    /// `self / divisor` when the division is exact, otherwise
    /// [`PolynomialError::NotDivisible`].
    pub fn divide_exact(
        &self,
        divisor: &IntegerPolynomial,
        run: &Run,
    ) -> Result<IntegerPolynomial, PolynomialError> {
        let (quotient, _) = long_division(self, divisor, true, run)?;
        Ok(quotient)
    }

    /// Pseudo-division: `(quotient, remainder)` with
    /// `lc^e * self = quotient * divisor + remainder`, `deg remainder <
    /// deg divisor`, `lc` the divisor's leading coefficient, and
    /// `e = max(deg self - deg divisor + 1, 0)`.
    pub fn pseudo_divide(
        &self,
        divisor: &IntegerPolynomial,
        run: &Run,
    ) -> Result<(IntegerPolynomial, IntegerPolynomial), PolynomialError> {
        let Some(divisor_degree) = divisor.degree() else {
            return Err(PolynomialError::DivisionByZero);
        };
        let Some(degree) = self.degree() else {
            return Ok((IntegerPolynomial::zero(), IntegerPolynomial::zero()));
        };
        if degree < divisor_degree {
            return Ok((IntegerPolynomial::zero(), self.clone()));
        }
        let leading = divisor.leading_coefficient();
        let mut remainder = self.coefficients.clone();
        let mut quotient = vec![Integer::ZERO; degree - divisor_degree + 1];
        // Step k (from the top) multiplies everything so far by lc, so the
        // division by lc is exact; after all steps the factor is lc^e.
        let mut step = degree - divisor_degree + 1;
        while step > 0 {
            step -= 1;
            run.check()?;
            let coefficient = remainder[step + divisor_degree].clone();
            let mut index = 0;
            while index < quotient.len() {
                quotient[index] = quotient[index].multiply(&leading, run)?;
                index += 1;
            }
            quotient[step] = coefficient.clone();
            let mut index = 0;
            while index < step + divisor_degree {
                remainder[index] = remainder[index].multiply(&leading, run)?;
                index += 1;
            }
            remainder[step + divisor_degree] = Integer::ZERO;
            let mut index = 0;
            while index < divisor_degree {
                let product = coefficient.multiply(&divisor.coefficients[index], run)?;
                remainder[step + index] = remainder[step + index].subtract(&product);
                index += 1;
            }
        }
        Ok((
            IntegerPolynomial::new(quotient),
            IntegerPolynomial::new(remainder),
        ))
    }
}

/// Schoolbook long division. With `exact`, a nonzero remainder is an error
/// (and the remainder returned is zero).
fn long_division(
    dividend: &IntegerPolynomial,
    divisor: &IntegerPolynomial,
    exact: bool,
    run: &Run,
) -> Result<(IntegerPolynomial, IntegerPolynomial), PolynomialError> {
    let Some(divisor_degree) = divisor.degree() else {
        return Err(PolynomialError::DivisionByZero);
    };
    let Some(degree) = dividend.degree() else {
        return Ok((IntegerPolynomial::zero(), IntegerPolynomial::zero()));
    };
    if degree < divisor_degree {
        if exact {
            return Err(PolynomialError::NotDivisible);
        }
        return Ok((IntegerPolynomial::zero(), dividend.clone()));
    }
    let leading = divisor.leading_coefficient();
    let mut remainder = dividend.coefficients.clone();
    let mut quotient = vec![Integer::ZERO; degree - divisor_degree + 1];
    let mut step = degree - divisor_degree + 1;
    while step > 0 {
        step -= 1;
        run.check()?;
        let top = &remainder[step + divisor_degree];
        if top.is_zero() {
            continue;
        }
        let (coefficient, rest) = top.divide_floor(&leading, run)?;
        if !rest.is_zero() {
            return Err(PolynomialError::NotDivisible);
        }
        let mut index = 0;
        while index <= divisor_degree {
            let product = coefficient.multiply(&divisor.coefficients[index], run)?;
            remainder[step + index] = remainder[step + index].subtract(&product);
            index += 1;
        }
        quotient[step] = coefficient;
    }
    let length = normalized_length(&remainder);
    if exact && length > 0 {
        return Err(PolynomialError::NotDivisible);
    }
    remainder.resize(length, Integer::ZERO);
    Ok((
        IntegerPolynomial::new(quotient),
        IntegerPolynomial::from_normalized(remainder),
    ))
}
