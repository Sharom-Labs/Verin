//! Pseudo-division, subresultant sequences, resultants, and discriminants
//! of integer polynomials in one main variable, the other variables
//! being coefficients.
//!
//! Search-free: every result is a polynomial identity or a determinant,
//! so the checks are independent recomputations (the pseudo-division
//! identity, the Sylvester determinant at sample points).

mod grid;
mod modular;
mod pseudo_division;
mod recursive;
mod subresultants;

use verin_execution::Run;

use crate::multivariate::exact_division::divide_exactly;
use crate::{MultivariateIntegerPolynomial, PolynomialError};
use recursive::{Coefficients, degree, join, leading, split};

type Polynomial = MultivariateIntegerPolynomial;

impl MultivariateIntegerPolynomial {
    /// Pseudo-division by `divisor` in `x_variable`: `(q, r)` with
    /// `lc(divisor)**(m - n + 1) * self = q * divisor + r` and
    /// `deg r < n`, where `m` and `n` are the degrees of `self` and
    /// `divisor` in `x_variable` and `lc` is the leading coefficient in
    /// it (a polynomial in the other variables). When `m < n`, `q = 0`
    /// and `r = self`.
    pub fn pseudo_divide(
        &self,
        divisor: &Polynomial,
        variable: usize,
        run: &Run,
    ) -> Result<(Polynomial, Polynomial), PolynomialError> {
        let (a, b) = self.split_pair(divisor, variable)?;
        let (quotient, remainder) = pseudo_division::pseudo_divide(&a, &b, true, run)?;
        Ok((
            join(&quotient, variable, self),
            join(&remainder, variable, self),
        ))
    }

    /// The remainder of [`pseudo_divide`](Self::pseudo_divide), without
    /// forming the quotient.
    pub fn pseudo_remainder(
        &self,
        divisor: &Polynomial,
        variable: usize,
        run: &Run,
    ) -> Result<Polynomial, PolynomialError> {
        let (a, b) = self.split_pair(divisor, variable)?;
        let (_, remainder) = pseudo_division::pseudo_divide(&a, &b, false, run)?;
        Ok(join(&remainder, variable, self))
    }

    /// The subresultant remainder sequence in `x_variable`, starting with
    /// the operand of larger degree (`self` on a tie): `[f, g, S_k, ...]`,
    /// where each element after `g` is the determinantal subresultant
    /// `S_{d - 1}(f, g)` with `d` the degree of the element before it, and
    /// the sequence stops before zero. Empty when both are zero; the
    /// nonzero one alone when the other is zero.
    pub fn subresultants(
        &self,
        other: &Polynomial,
        variable: usize,
        run: &Run,
    ) -> Result<Vec<Polynomial>, PolynomialError> {
        let (a, b) = self.split_pair(other, variable)?;
        let (f, g) = if degree(&a) < degree(&b) {
            (b, a)
        } else {
            (a, b)
        };
        if f.is_empty() {
            return Ok(Vec::new());
        }
        let sequence = subresultants::sequence(&f, &g, run)?;
        Ok(sequence
            .polynomials
            .iter()
            .map(|coefficients| join(coefficients, variable, self))
            .collect())
    }

    /// The resultant in `x_variable`: the determinant of the Sylvester
    /// matrix of `self` (degree `m`) and `other` (degree `n`), `n` rows of
    /// `self`'s coefficients above `m` rows of `other`'s. Zero when either
    /// is zero; `other**m` when `n = 0`.
    pub fn resultant(
        &self,
        other: &Polynomial,
        variable: usize,
        run: &Run,
    ) -> Result<Polynomial, PolynomialError> {
        let (a, b) = self.split_pair(other, variable)?;
        resultant_of(&a, &b, run).map(|value| value.unwrap_or_else(|| self.zero_like()))
    }

    /// The discriminant in `x_variable`:
    /// `(-1)**(m (m - 1) / 2) * resultant(self, d self / d x) / lc(self)`
    /// for degree `m >= 1` (`1` for linear polynomials). `None` below
    /// degree one, where it is not defined.
    pub fn discriminant(
        &self,
        variable: usize,
        run: &Run,
    ) -> Result<Option<Polynomial>, PolynomialError> {
        if variable >= self.variable_count() {
            return Err(PolynomialError::DifferentRings);
        }
        let a = split(self, variable)?;
        let Some(m) = degree(&a).filter(|&m| m >= 1) else {
            return Ok(None);
        };
        let derivative = self.derivative(variable, run)?;
        let b = split(&derivative, variable)?;
        let Some(resultant) = resultant_of(&a, &b, run)? else {
            return Ok(Some(self.zero_like()));
        };
        let lead = leading(&a);
        let quotient = if resultant.is_zero() {
            resultant
        } else {
            divide_exactly(&resultant, lead, run)?.ok_or(PolynomialError::NotDivisible)?
        };
        Ok(Some(if (m * (m - 1) / 2) % 2 == 1 {
            quotient.negate()
        } else {
            quotient
        }))
    }

    fn split_pair(
        &self,
        other: &Polynomial,
        variable: usize,
    ) -> Result<(Coefficients, Coefficients), PolynomialError> {
        if self.variable_count() != other.variable_count() || self.order() != other.order() {
            return Err(PolynomialError::DifferentRings);
        }
        if variable >= self.variable_count() {
            return Err(PolynomialError::DifferentRings);
        }
        Ok((split(self, variable)?, split(other, variable)?))
    }

    fn zero_like(&self) -> Polynomial {
        Polynomial::zero(self.variable_count(), self.order())
    }
}

/// The resultant of split polynomials; `None` when one is zero.
fn resultant_of(
    a: &[Polynomial],
    b: &[Polynomial],
    run: &Run,
) -> Result<Option<Polynomial>, PolynomialError> {
    let (Some(m), Some(n)) = (degree(a), degree(b)) else {
        return Ok(None);
    };
    if let Some(resultant) = modular::resultant(a, b, run)? {
        return Ok(Some(resultant));
    }
    if let Some(resultant) = grid::resultant(a, b, run)? {
        return Ok(Some(resultant));
    }
    let swapped = m < n;
    let (f, g) = if swapped { (b, a) } else { (a, b) };
    let sequence = subresultants::sequence(f, g, run)?;
    let last = sequence.polynomials.last().expect("nonempty");
    if degree(last) != Some(0) {
        let zero = Polynomial::zero(leading(a).variable_count(), leading(a).order());
        return Ok(Some(zero));
    }
    let value = sequence.principal.last().expect("nonempty").clone();
    let negate = swapped && (m * n) % 2 == 1;
    Ok(Some(if negate { value.negate() } else { value }))
}
