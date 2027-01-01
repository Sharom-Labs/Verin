//! Division: the Aeneas-targeted core.

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::rows::{scale_prefix, subtract_scaled_row};
use super::{IntegerPolynomial, modular_division, normalized_length};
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
        if let Some(quotient) = modular_division::divide_exact(self, divisor, run)? {
            return Ok(quotient);
        }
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
            pseudo_step(&mut remainder, &mut quotient, step, divisor, &leading, run)?;
        }
        Ok((
            IntegerPolynomial::new(quotient),
            IntegerPolynomial::new(remainder),
        ))
    }
}

/// One step of pseudo-division: multiplies everything so far by `leading`
/// so that eliminating the top coefficient is exact. Loop-free.
fn pseudo_step(
    remainder: &mut [Integer],
    quotient: &mut [Integer],
    step: usize,
    divisor: &IntegerPolynomial,
    leading: &Integer,
    run: &Run,
) -> Result<(), PolynomialError> {
    // The run is checked here, not in the caller's loop: Aeneas needs every
    // early exit of a loop to have the same error type.
    run.check()?;
    let divisor_degree = divisor.coefficients.len() - 1;
    let coefficient = remainder[step + divisor_degree].clone();
    let quotient_length = quotient.len();
    scale_prefix(quotient, quotient_length, leading, run)?;
    quotient[step] = coefficient.clone();
    scale_prefix(remainder, step + divisor_degree, leading, run)?;
    remainder[step + divisor_degree] = Integer::ZERO;
    subtract_scaled_row(
        remainder,
        step,
        &coefficient,
        &divisor.coefficients,
        divisor_degree,
        run,
    )?;
    Ok(())
}

/// One step of long division: removes the coefficient of
/// `x^(step + deg divisor)` from `remainder` and records the quotient
/// coefficient; [`PolynomialError::NotDivisible`] when the leading
/// coefficient does not divide it.
/// Loop-free, so the caller's loop has a single early exit (as Aeneas
/// needs).
fn eliminate_top(
    remainder: &mut [Integer],
    quotient: &mut [Integer],
    step: usize,
    divisor: &IntegerPolynomial,
    leading: &Integer,
    run: &Run,
) -> Result<(), PolynomialError> {
    run.check()?;
    let divisor_degree = divisor.coefficients.len() - 1;
    let top = &remainder[step + divisor_degree];
    if top.is_zero() {
        return Ok(());
    }
    let (coefficient, rest) = top.divide_floor(leading, run)?;
    if !rest.is_zero() {
        return Err(PolynomialError::NotDivisible);
    }
    subtract_scaled_row(
        remainder,
        step,
        &coefficient,
        &divisor.coefficients,
        divisor_degree + 1,
        run,
    )?;
    quotient[step] = coefficient;
    Ok(())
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
        eliminate_top(&mut remainder, &mut quotient, step, divisor, &leading, run)?;
    }
    let length = normalized_length(&remainder);
    // A tail expression, not an early return: Aeneas rejects a function
    // whose loop and a later return share an exit.
    if exact && length > 0 {
        Err(PolynomialError::NotDivisible)
    } else {
        remainder.resize(length, Integer::ZERO);
        Ok((
            IntegerPolynomial::new(quotient),
            IntegerPolynomial::from_normalized(remainder),
        ))
    }
}
