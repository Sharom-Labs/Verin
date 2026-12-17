//! Division with remainder over a field: the Aeneas-targeted core.

use cedar_arithmetic::Rational;
use cedar_execution::Run;

use super::rows::subtract_scaled_row;
use super::{RationalPolynomial, normalized_length};
use crate::PolynomialError;

/// One step of long division: removes the coefficient of
/// `x^(step + deg divisor)` and records the quotient coefficient.
/// Loop-free, so the caller's loop has a single early exit (as Aeneas
/// needs).
fn eliminate_top(
    remainder: &mut [Rational],
    quotient: &mut [Rational],
    step: usize,
    divisor: &RationalPolynomial,
    inverse: &Rational,
    run: &Run,
) -> Result<(), PolynomialError> {
    // Checked here, not in the caller's loop: Aeneas needs every early exit
    // of a loop to have the same error type.
    run.check()?;
    let divisor_degree = divisor.coefficients.len() - 1;
    if remainder[step + divisor_degree].is_zero() {
        return Ok(());
    }
    let coefficient = remainder[step + divisor_degree].multiply(inverse, run)?;
    subtract_scaled_row(
        remainder,
        step,
        &coefficient,
        &divisor.coefficients,
        divisor_degree,
        run,
    )?;
    // Exactly cancelled by construction.
    remainder[step + divisor_degree] = Rational::ZERO;
    quotient[step] = coefficient;
    Ok(())
}

impl RationalPolynomial {
    /// `(quotient, remainder)` with `self = quotient * divisor + remainder`
    /// and `deg remainder < deg divisor`.
    pub fn divide_with_remainder(
        &self,
        divisor: &RationalPolynomial,
        run: &Run,
    ) -> Result<(RationalPolynomial, RationalPolynomial), PolynomialError> {
        let Some(divisor_degree) = divisor.degree() else {
            return Err(PolynomialError::DivisionByZero);
        };
        let Some(degree) = self.degree() else {
            return Ok((RationalPolynomial::zero(), RationalPolynomial::zero()));
        };
        if degree < divisor_degree {
            return Ok((RationalPolynomial::zero(), self.clone()));
        }
        let inverse = divisor.leading_coefficient().reciprocal()?;
        let mut remainder = self.coefficients.clone();
        let mut quotient = vec![Rational::ZERO; degree - divisor_degree + 1];
        let mut step = degree - divisor_degree + 1;
        while step > 0 {
            step -= 1;
            eliminate_top(&mut remainder, &mut quotient, step, divisor, &inverse, run)?;
        }
        let length = normalized_length(&remainder);
        remainder.resize(length, Rational::ZERO);
        Ok((
            RationalPolynomial::new(quotient),
            RationalPolynomial::from_normalized(remainder),
        ))
    }

    /// `self / divisor` when the division is exact, otherwise
    /// [`PolynomialError::NotDivisible`].
    pub fn divide_exact(
        &self,
        divisor: &RationalPolynomial,
        run: &Run,
    ) -> Result<RationalPolynomial, PolynomialError> {
        let (quotient, remainder) = self.divide_with_remainder(divisor, run)?;
        if remainder.is_zero() {
            Ok(quotient)
        } else {
            Err(PolynomialError::NotDivisible)
        }
    }

    /// The monic associate (zero stays zero).
    pub fn make_monic(&self, run: &Run) -> Result<RationalPolynomial, PolynomialError> {
        if self.is_zero() {
            return Ok(self.clone());
        }
        let inverse = self.leading_coefficient().reciprocal()?;
        Ok(self.scale(&inverse, run)?)
    }
}
