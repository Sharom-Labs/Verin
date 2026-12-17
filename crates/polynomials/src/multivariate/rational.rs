//! Sparse multivariate polynomials over the rationals.

mod core;

use cedar_arithmetic::{Integer, Rational};
use cedar_execution::{Interrupt, Run};

use super::{Monomial, MonomialOrder};
use crate::PolynomialError;

/// Terms between two cancellation checks.
const TERMS_PER_CHECK: usize = 1024;

/// A polynomial in `variable_count` variables with rational coefficients,
/// stored as terms sorted by the monomial order, largest first.
///
/// The form is unique (no zero coefficients, no repeated monomials, terms
/// strictly decreasing), so derived equality and hashing are value equality
/// and hashing. The number of variables and the order are part of the
/// value: operations on polynomials from different rings are
/// [`PolynomialError::DifferentRings`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MultivariateRationalPolynomial {
    variable_count: usize,
    order: MonomialOrder,
    terms: Vec<(Monomial, Rational)>,
}

impl MultivariateRationalPolynomial {
    /// Sorts the terms, combines repeated monomials, and drops zeros. Every
    /// monomial must have `variable_count` exponents.
    pub fn new(
        variable_count: usize,
        order: MonomialOrder,
        terms: Vec<(Monomial, Rational)>,
        run: &Run,
    ) -> Result<MultivariateRationalPolynomial, PolynomialError> {
        let mut index = 0;
        while index < terms.len() {
            if terms[index].0.variable_count() != variable_count {
                return Err(PolynomialError::DifferentRings);
            }
            index += 1;
        }
        Ok(MultivariateRationalPolynomial {
            variable_count,
            order,
            terms: normalize(terms, order, run)?,
        })
    }

    pub fn zero(variable_count: usize, order: MonomialOrder) -> MultivariateRationalPolynomial {
        MultivariateRationalPolynomial {
            variable_count,
            order,
            terms: Vec::new(),
        }
    }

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
    pub fn variable(
        variable_count: usize,
        order: MonomialOrder,
        index: usize,
    ) -> Option<MultivariateRationalPolynomial> {
        let monomial = Monomial::variable(variable_count, index)?;
        Some(MultivariateRationalPolynomial {
            variable_count,
            order,
            terms: vec![(monomial, Rational::ONE)],
        })
    }

    pub fn variable_count(&self) -> usize {
        self.variable_count
    }

    pub fn order(&self) -> MonomialOrder {
        self.order
    }

    /// Terms in decreasing monomial order, with nonzero coefficients.
    pub fn terms(&self) -> &[(Monomial, Rational)] {
        &self.terms
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// The largest term in the monomial order; `None` for zero.
    pub fn leading_term(&self) -> Option<&(Monomial, Rational)> {
        self.terms.first()
    }

    /// The largest total degree of a term; `None` for zero.
    pub fn total_degree(&self) -> Option<u64> {
        let mut degree = None;
        let mut index = 0;
        while index < self.terms.len() {
            let term_degree = self.terms[index].0.total_degree();
            degree = Some(degree.map_or(term_degree, |d: u64| d.max(term_degree)));
            index += 1;
        }
        degree
    }

    /// The same polynomial with its terms sorted by another order.
    pub fn with_order(&self, order: MonomialOrder) -> MultivariateRationalPolynomial {
        // Distinct monomials never combine, so reordering needs no arithmetic.
        let mut terms = self.terms.clone();
        terms.sort_by(|left, right| right.0.compare(&left.0, order));
        MultivariateRationalPolynomial {
            variable_count: self.variable_count,
            order,
            terms,
        }
    }

    pub fn negate(&self) -> MultivariateRationalPolynomial {
        let mut terms = Vec::with_capacity(self.terms.len());
        let mut index = 0;
        while index < self.terms.len() {
            let (monomial, coefficient) = &self.terms[index];
            terms.push((monomial.clone(), coefficient.negate()));
            index += 1;
        }
        self.with_terms(terms)
    }

    /// The product: all term products, sorted and combined.
    pub fn multiply(
        &self,
        other: &MultivariateRationalPolynomial,
        run: &Run,
    ) -> Result<MultivariateRationalPolynomial, PolynomialError> {
        self.check_ring(other)?;
        run.check()?;
        let mut products = Vec::with_capacity(self.terms.len() * other.terms.len());
        let mut since_check = 0;
        let mut i = 0;
        while i < self.terms.len() {
            push_products(&mut products, &self.terms[i], &other.terms, run)?;
            since_check += other.terms.len();
            if since_check >= TERMS_PER_CHECK {
                run.check()?;
                since_check = 0;
            }
            i += 1;
        }
        Ok(self.with_terms(normalize(products, self.order, run)?))
    }

    /// The value at `point` (one value per variable).
    pub fn evaluate(&self, point: &[Rational], run: &Run) -> Result<Rational, PolynomialError> {
        if point.len() != self.variable_count {
            return Err(PolynomialError::DifferentRings);
        }
        let mut value = Rational::ZERO;
        let mut index = 0;
        while index < self.terms.len() {
            run.check()?;
            let term = evaluate_term(&self.terms[index], point, run)?;
            value = value.add(&term, run)?;
            index += 1;
        }
        Ok(value)
    }

    /// The partial derivative with respect to `x_variable`.
    pub fn derivative(
        &self,
        variable: usize,
        run: &Run,
    ) -> Result<MultivariateRationalPolynomial, PolynomialError> {
        if variable >= self.variable_count {
            return Err(PolynomialError::DifferentRings);
        }
        let mut terms = Vec::new();
        let mut index = 0;
        while index < self.terms.len() {
            let (monomial, coefficient) = &self.terms[index];
            let exponent = monomial.exponents()[variable];
            if exponent > 0 {
                let monomial = monomial.with_exponent(variable, exponent - 1);
                let factor = Rational::from_integer(Integer::from_u64(exponent as u64));
                terms.push((monomial, coefficient.multiply(&factor, run)?));
            }
            index += 1;
        }
        // Lowering one exponent can reorder terms under some orders.
        Ok(self.with_terms(normalize(terms, self.order, run)?))
    }
}

/// Appends `term * t` for every term `t` of `terms`.
fn push_products(
    products: &mut Vec<(Monomial, Rational)>,
    term: &(Monomial, Rational),
    terms: &[(Monomial, Rational)],
    run: &Run,
) -> Result<(), PolynomialError> {
    let mut j = 0;
    while j < terms.len() {
        let monomial = term.0.multiply(&terms[j].0)?;
        let coefficient = term.1.multiply(&terms[j].1, run)?;
        products.push((monomial, coefficient));
        j += 1;
    }
    Ok(())
}

/// The value of one term at `point`.
fn evaluate_term(
    term: &(Monomial, Rational),
    point: &[Rational],
    run: &Run,
) -> Result<Rational, PolynomialError> {
    let (monomial, coefficient) = term;
    let mut value = coefficient.clone();
    let mut variable = 0;
    while variable < point.len() {
        let exponent = monomial.exponents()[variable];
        if exponent > 0 {
            value = value.multiply(&point[variable].power(exponent as i64, run)?, run)?;
        }
        variable += 1;
    }
    Ok(value)
}

/// Sorts terms in decreasing order, sums repeated monomials, drops zeros.
fn normalize(
    terms: Vec<(Monomial, Rational)>,
    order: MonomialOrder,
    run: &Run,
) -> Result<Vec<(Monomial, Rational)>, Interrupt> {
    let mut terms = terms;
    terms.sort_by(|left, right| right.0.compare(&left.0, order));
    let mut result: Vec<(Monomial, Rational)> = Vec::with_capacity(terms.len());
    for (monomial, coefficient) in terms {
        let length = result.len();
        if length > 0 && result[length - 1].0 == monomial {
            result[length - 1].1 = result[length - 1].1.add(&coefficient, run)?;
        } else {
            if length > 0 && result[length - 1].1.is_zero() {
                result.pop();
            }
            result.push((monomial, coefficient));
        }
    }
    if result.last().is_some_and(|term| term.1.is_zero()) {
        result.pop();
    }
    Ok(result)
}
