//! Sequential core for sparse polynomials over the integers.

use std::cmp::Ordering;

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::MultivariateIntegerPolynomial;
use crate::{Monomial, MonomialOrder, PolynomialError};

impl MultivariateIntegerPolynomial {
    pub fn add(
        &self,
        other: &MultivariateIntegerPolynomial,
    ) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
        self.check_ring(other)?;
        Ok(self.with_terms(merge(&self.terms, &other.terms, false, self.order)))
    }

    pub fn subtract(
        &self,
        other: &MultivariateIntegerPolynomial,
    ) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
        self.check_ring(other)?;
        Ok(self.with_terms(merge(&self.terms, &other.terms, true, self.order)))
    }

    /// `self * coefficient * monomial`.
    pub fn multiply_by_term(
        &self,
        monomial: &Monomial,
        coefficient: &Integer,
        run: &Run,
    ) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
        if monomial.variable_count() != self.variable_count {
            return Err(PolynomialError::DifferentRings);
        }
        if coefficient.is_zero() {
            return Ok(self.with_terms(Vec::new()));
        }
        let mut terms = Vec::with_capacity(self.terms.len());
        let mut index = 0;
        while index < self.terms.len() {
            let (term_monomial, term_coefficient) = &self.terms[index];
            // Multiplying by a monomial keeps the order of the terms.
            terms.push((
                term_monomial.multiply(monomial)?,
                term_coefficient.multiply(coefficient, run)?,
            ));
            index += 1;
        }
        Ok(self.with_terms(terms))
    }

    /// Division by an ordered list of divisors (Cox, Little, and O'Shea,
    /// Ideals, Varieties, and Algorithms, section 2.3): `(quotients,
    /// remainder)` with `self = Σ quotients[i] * divisors[i] + remainder`,
    /// where no term of the remainder is divisible by a divisor's leading
    /// term whose coefficient divides it. Over the integers a leading term
    /// is used only when its coefficient divides exactly.
    pub fn divide_by_list(
        &self,
        divisors: &[MultivariateIntegerPolynomial],
        run: &Run,
    ) -> Result<
        (
            Vec<MultivariateIntegerPolynomial>,
            MultivariateIntegerPolynomial,
        ),
        PolynomialError,
    > {
        self.check_divisors(divisors)?;
        let mut quotient_terms: Vec<Vec<(Monomial, Integer)>> = Vec::with_capacity(divisors.len());
        let mut index = 0;
        while index < divisors.len() {
            quotient_terms.push(Vec::new());
            index += 1;
        }
        let mut remainder_terms = Vec::new();
        let mut current = self.clone();
        while let Some((monomial, coefficient)) = current.terms.first().cloned() {
            run.check()?;
            let division = first_division(&monomial, &coefficient, divisors, run)?;
            if let Some((index, quotient_monomial, quotient_coefficient)) = division {
                let step = divisors[index].multiply_by_term(
                    &quotient_monomial,
                    &quotient_coefficient,
                    run,
                )?;
                current = current.subtract(&step)?;
                // Quotient terms arrive in decreasing order.
                quotient_terms[index].push((quotient_monomial, quotient_coefficient));
            } else {
                remainder_terms.push((monomial, coefficient));
                current.terms.remove(0);
            }
        }
        let mut quotients = Vec::with_capacity(divisors.len());
        let mut index = 0;
        while index < quotient_terms.len() {
            let terms = std::mem::take(&mut quotient_terms[index]);
            quotients.push(self.with_terms(terms));
            index += 1;
        }
        Ok((quotients, self.with_terms(remainder_terms)))
    }

    /// `self / divisor` when the division is exact, otherwise
    /// [`PolynomialError::NotDivisible`].
    pub fn divide_exact(
        &self,
        divisor: &MultivariateIntegerPolynomial,
        run: &Run,
    ) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
        let (mut quotients, remainder) = self.divide_by_list(std::slice::from_ref(divisor), run)?;
        if !remainder.is_zero() {
            return Err(PolynomialError::NotDivisible);
        }
        Ok(quotients.remove(0))
    }

    /// Every divisor is nonzero and in this ring. A separate function: Aeneas
    /// rejects two loops with early exits in one function.
    fn check_divisors(
        &self,
        divisors: &[MultivariateIntegerPolynomial],
    ) -> Result<(), PolynomialError> {
        let mut index = 0;
        while index < divisors.len() {
            self.check_ring(&divisors[index])?;
            if divisors[index].is_zero() {
                return Err(PolynomialError::DivisionByZero);
            }
            index += 1;
        }
        Ok(())
    }

    pub(super) fn check_ring(
        &self,
        other: &MultivariateIntegerPolynomial,
    ) -> Result<(), PolynomialError> {
        if self.variable_count == other.variable_count && self.order == other.order {
            Ok(())
        } else {
            Err(PolynomialError::DifferentRings)
        }
    }

    pub(super) fn with_terms(
        &self,
        terms: Vec<(Monomial, Integer)>,
    ) -> MultivariateIntegerPolynomial {
        MultivariateIntegerPolynomial {
            variable_count: self.variable_count,
            order: self.order,
            terms,
        }
    }

    /// Sequential reference product: multiply by each term and merge the
    /// sorted rows. Unlike `multiply`, this never packs or sorts keys or
    /// partitions the work among threads.
    pub fn multiply_schoolbook(
        &self,
        other: &MultivariateIntegerPolynomial,
        run: &Run,
    ) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
        self.check_ring(other)?;
        run.check()?;
        let mut result = self.with_terms(Vec::new());
        let mut index = 0;
        while index < self.terms.len() {
            result = schoolbook_row(result, &self.terms[index], other, run)?;
            index += 1;
        }
        Ok(result)
    }
}

fn schoolbook_row(
    total: MultivariateIntegerPolynomial,
    term: &(Monomial, Integer),
    other: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
    run.check()?;
    let row = other.multiply_by_term(&term.0, &term.1, run)?;
    total.add(&row)
}

/// The first divisor whose leading term divides the term `coefficient *
/// monomial`, with the quotient term.
fn first_division(
    monomial: &Monomial,
    coefficient: &Integer,
    divisors: &[MultivariateIntegerPolynomial],
    run: &Run,
) -> Result<Option<(usize, Monomial, Integer)>, PolynomialError> {
    let mut index = 0;
    while index < divisors.len() {
        let (leading_monomial, leading_coefficient) = &divisors[index].terms[0];
        if let Some(quotient_monomial) = monomial.divide(leading_monomial) {
            let (quotient, rest) = coefficient.divide_floor(leading_coefficient, run)?;
            if rest.is_zero() {
                return Ok(Some((index, quotient_monomial, quotient)));
            }
        }
        index += 1;
    }
    Ok(None)
}

/// Merges two normalized term lists (`left - right` when `subtract`).
fn merge(
    left: &[(Monomial, Integer)],
    right: &[(Monomial, Integer)],
    subtract: bool,
    order: MonomialOrder,
) -> Vec<(Monomial, Integer)> {
    let mut result = Vec::with_capacity(left.len() + right.len());
    let mut i = 0;
    let mut j = 0;
    while i < left.len() || j < right.len() {
        let comparison = if i == left.len() {
            Ordering::Less
        } else if j == right.len() {
            Ordering::Greater
        } else {
            left[i].0.compare(&right[j].0, order)
        };
        match comparison {
            Ordering::Greater => {
                result.push(left[i].clone());
                i += 1;
            }
            Ordering::Less => {
                let coefficient = if subtract {
                    right[j].1.negate()
                } else {
                    right[j].1.clone()
                };
                result.push((right[j].0.clone(), coefficient));
                j += 1;
            }
            Ordering::Equal => {
                let coefficient = if subtract {
                    left[i].1.subtract(&right[j].1)
                } else {
                    left[i].1.add(&right[j].1)
                };
                if !coefficient.is_zero() {
                    result.push((left[i].0.clone(), coefficient));
                }
                i += 1;
                j += 1;
            }
        }
    }
    result
}
