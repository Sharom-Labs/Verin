//! Sequential core for sparse polynomials over the rationals.

use std::cmp::Ordering;

use verin_arithmetic::Rational;
use verin_execution::{Interrupt, Run};

use super::MultivariateRationalPolynomial;
use crate::{Monomial, MonomialOrder, PolynomialError};

impl MultivariateRationalPolynomial {
    pub fn add(
        &self,
        other: &MultivariateRationalPolynomial,
        run: &Run,
    ) -> Result<MultivariateRationalPolynomial, PolynomialError> {
        self.check_ring(other)?;
        Ok(self.with_terms(merge(&self.terms, &other.terms, false, self.order, run)?))
    }

    pub fn subtract(
        &self,
        other: &MultivariateRationalPolynomial,
        run: &Run,
    ) -> Result<MultivariateRationalPolynomial, PolynomialError> {
        self.check_ring(other)?;
        Ok(self.with_terms(merge(&self.terms, &other.terms, true, self.order, run)?))
    }

    /// `self * coefficient * monomial`.
    pub fn multiply_by_term(
        &self,
        monomial: &Monomial,
        coefficient: &Rational,
        run: &Run,
    ) -> Result<MultivariateRationalPolynomial, PolynomialError> {
        if monomial.variable_count() != self.variable_count {
            return Err(PolynomialError::DifferentRings);
        }
        if coefficient.is_zero() {
            return Ok(self.with_terms(Vec::new()));
        }
        if *coefficient == Rational::ONE && monomial.total_degree() == 0 {
            run.check()?;
            return Ok(self.clone());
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
    /// where no term of the remainder is divisible by any divisor's leading
    /// monomial.
    pub fn divide_by_list(
        &self,
        divisors: &[MultivariateRationalPolynomial],
        run: &Run,
    ) -> Result<
        (
            Vec<MultivariateRationalPolynomial>,
            MultivariateRationalPolynomial,
        ),
        PolynomialError,
    > {
        self.check_divisors(divisors)?;
        let mut quotient_terms: Vec<Vec<(Monomial, Rational)>> = Vec::with_capacity(divisors.len());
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
                current = current.subtract(&step, run)?;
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
        divisor: &MultivariateRationalPolynomial,
        run: &Run,
    ) -> Result<MultivariateRationalPolynomial, PolynomialError> {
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
        divisors: &[MultivariateRationalPolynomial],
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
        other: &MultivariateRationalPolynomial,
    ) -> Result<(), PolynomialError> {
        if self.variable_count == other.variable_count && self.order == other.order {
            Ok(())
        } else {
            Err(PolynomialError::DifferentRings)
        }
    }

    pub(super) fn with_terms(
        &self,
        terms: Vec<(Monomial, Rational)>,
    ) -> MultivariateRationalPolynomial {
        MultivariateRationalPolynomial {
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
        other: &MultivariateRationalPolynomial,
        run: &Run,
    ) -> Result<MultivariateRationalPolynomial, PolynomialError> {
        self.check_ring(other)?;
        run.check()?;
        if self.is_zero() || other.is_zero() {
            return Ok(self.with_terms(Vec::new()));
        }
        // A single sorted row needs no merge. In particular the exact
        // checker frequently multiplies a whole polynomial by one.
        if let [(monomial, coefficient)] = other.terms.as_slice() {
            return self.multiply_by_term(monomial, coefficient, run);
        }
        let (monomial, coefficient) = &self.terms[0];
        let mut result = other.multiply_by_term(monomial, coefficient, run)?;
        let mut index = 1;
        while index < self.terms.len() {
            result = schoolbook_row(result, &self.terms[index], other, run)?;
            index += 1;
        }
        Ok(result)
    }
}

fn schoolbook_row(
    total: MultivariateRationalPolynomial,
    term: &(Monomial, Rational),
    other: &MultivariateRationalPolynomial,
    run: &Run,
) -> Result<MultivariateRationalPolynomial, PolynomialError> {
    run.check()?;
    let row = other.multiply_by_term(&term.0, &term.1, run)?;
    total.add(&row, run)
}

/// The first divisor whose leading term divides the term `coefficient *
/// monomial`, with the quotient term.
fn first_division(
    monomial: &Monomial,
    coefficient: &Rational,
    divisors: &[MultivariateRationalPolynomial],
    run: &Run,
) -> Result<Option<(usize, Monomial, Rational)>, PolynomialError> {
    let mut index = 0;
    while index < divisors.len() {
        let (leading_monomial, leading_coefficient) = &divisors[index].terms[0];
        if let Some(quotient_monomial) = monomial.divide(leading_monomial) {
            let quotient = coefficient.divide(leading_coefficient, run)?;
            return Ok(Some((index, quotient_monomial, quotient)));
        }
        index += 1;
    }
    Ok(None)
}

/// Merges two normalized term lists (`left - right` when `subtract`).
fn merge(
    left: &[(Monomial, Rational)],
    right: &[(Monomial, Rational)],
    subtract: bool,
    order: MonomialOrder,
    run: &Run,
) -> Result<Vec<(Monomial, Rational)>, Interrupt> {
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
                let coefficient = combine(&left[i].1, &right[j].1, subtract, run)?;
                push_nonzero(&mut result, &left[i].0, coefficient);
                i += 1;
                j += 1;
            }
        }
    }
    Ok(result)
}

/// `left - right` when `subtract`, else `left + right`. A helper so the
/// merge loop has one early exit, as Aeneas needs.
fn combine(
    left: &Rational,
    right: &Rational,
    subtract: bool,
    run: &Run,
) -> Result<Rational, Interrupt> {
    if subtract {
        left.subtract(right, run)
    } else {
        left.add(right, run)
    }
}

/// Appends the term unless its coefficient is zero.
fn push_nonzero(
    result: &mut Vec<(Monomial, Rational)>,
    monomial: &Monomial,
    coefficient: Rational,
) {
    if !coefficient.is_zero() {
        result.push((monomial.clone(), coefficient));
    }
}

impl MultivariateRationalPolynomial {
    /// Size guard for clients of the extracted arithmetic. Unlike a slice of
    /// terms this does not expose the coefficient buffer across the boundary.
    pub fn term_count(&self) -> usize {
        self.terms.len()
    }
}

impl MultivariateRationalPolynomial {
    pub fn constant(
        variable_count: usize,
        order: MonomialOrder,
        value: Rational,
    ) -> MultivariateRationalPolynomial {
        let mut terms = Vec::new();
        if !value.is_zero() {
            terms.push((Monomial::one(variable_count), value));
        }
        MultivariateRationalPolynomial {
            variable_count,
            order,
            terms,
        }
    }

    /// The variable `x_index`, or `None` when `index` is out of range.
    #[allow(clippy::question_mark, clippy::vec_init_then_push)] // Use only extracted Option and Vec primitives.
    pub fn variable(
        variable_count: usize,
        order: MonomialOrder,
        index: usize,
    ) -> Option<MultivariateRationalPolynomial> {
        let Some(monomial) = Monomial::variable(variable_count, index) else {
            return None;
        };
        let mut terms = Vec::new();
        terms.push((monomial, Rational::ONE));
        Some(MultivariateRationalPolynomial {
            variable_count,
            order,
            terms,
        })
    }

    /// A positive exponent hint for zero-set witnesses. The checker verifies
    /// divisibility independently; no conclusion relies on the degree bound.
    pub fn witness_exponent(&self) -> u64 {
        let mut bound = 1;
        let mut i = 0;
        while i < self.terms.len() {
            let d = self.terms[i].0.total_degree();
            if d > bound {
                bound = d;
            }
            i += 1;
        }
        bound
    }
}
