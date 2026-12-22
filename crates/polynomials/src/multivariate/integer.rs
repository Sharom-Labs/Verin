//! Sparse multivariate polynomials over the integers.

mod core;

use std::cmp::{Ordering, Reverse};

use verin_arithmetic::Integer;
use verin_execution::{Interrupt, Run};

use super::packed::Packing;
use super::product::multiply_packed;
use super::{Monomial, MonomialOrder};
use crate::PolynomialError;

/// Terms between two cancellation checks.
const TERMS_PER_CHECK: usize = 1024;

/// A polynomial in `variable_count` variables with integer coefficients,
/// stored as terms sorted by the monomial order, largest first.
///
/// The form is unique (no zero coefficients, no repeated monomials, terms
/// strictly decreasing), so derived equality and hashing are value equality
/// and hashing. The number of variables and the order are part of the
/// value: operations on polynomials from different rings are
/// [`PolynomialError::DifferentRings`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MultivariateIntegerPolynomial {
    variable_count: usize,
    order: MonomialOrder,
    terms: Vec<(Monomial, Integer)>,
}

impl MultivariateIntegerPolynomial {
    /// Sorts the terms, combines repeated monomials, and drops zeros. Every
    /// monomial must have `variable_count` exponents.
    pub fn new(
        variable_count: usize,
        order: MonomialOrder,
        terms: Vec<(Monomial, Integer)>,
    ) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
        let mut index = 0;
        while index < terms.len() {
            if terms[index].0.variable_count() != variable_count {
                return Err(PolynomialError::DifferentRings);
            }
            index += 1;
        }
        Ok(MultivariateIntegerPolynomial {
            variable_count,
            order,
            terms: normalize(terms, order),
        })
    }

    /// Terms already in the unique form: strictly decreasing in `order`,
    /// no zero coefficients, `variable_count` exponents each.
    pub(crate) fn from_sorted_terms(
        variable_count: usize,
        order: MonomialOrder,
        terms: Vec<(Monomial, Integer)>,
    ) -> MultivariateIntegerPolynomial {
        debug_assert!(
            terms
                .windows(2)
                .all(|pair| { pair[0].0.compare(&pair[1].0, order) == Ordering::Greater })
        );
        debug_assert!(terms.iter().all(|(monomial, coefficient)| {
            !coefficient.is_zero() && monomial.variable_count() == variable_count
        }));
        MultivariateIntegerPolynomial {
            variable_count,
            order,
            terms,
        }
    }

    pub fn zero(variable_count: usize, order: MonomialOrder) -> MultivariateIntegerPolynomial {
        MultivariateIntegerPolynomial {
            variable_count,
            order,
            terms: Vec::new(),
        }
    }

    pub fn constant(
        variable_count: usize,
        order: MonomialOrder,
        value: Integer,
    ) -> MultivariateIntegerPolynomial {
        let mut terms = Vec::new();
        if !value.is_zero() {
            terms.push((Monomial::one(variable_count), value));
        }
        MultivariateIntegerPolynomial {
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
    ) -> Option<MultivariateIntegerPolynomial> {
        let monomial = Monomial::variable(variable_count, index)?;
        Some(MultivariateIntegerPolynomial {
            variable_count,
            order,
            terms: vec![(monomial, Integer::ONE)],
        })
    }

    pub fn variable_count(&self) -> usize {
        self.variable_count
    }

    pub fn order(&self) -> MonomialOrder {
        self.order
    }

    /// Terms in decreasing monomial order, with nonzero coefficients.
    pub fn terms(&self) -> &[(Monomial, Integer)] {
        &self.terms
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// The largest term in the monomial order; `None` for zero.
    pub fn leading_term(&self) -> Option<&(Monomial, Integer)> {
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
    pub fn with_order(&self, order: MonomialOrder) -> MultivariateIntegerPolynomial {
        if order == self.order {
            return self.clone();
        }
        MultivariateIntegerPolynomial {
            variable_count: self.variable_count,
            order,
            terms: normalize(self.terms.clone(), order),
        }
    }

    pub fn negate(&self) -> MultivariateIntegerPolynomial {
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
        other: &MultivariateIntegerPolynomial,
        run: &Run,
    ) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
        self.check_ring(other)?;
        run.check()?;
        if self.terms.is_empty() || other.terms.is_empty() {
            return Ok(self.with_terms(Vec::new()));
        }
        // Multiplying by one term keeps the order of the terms.
        if let [(monomial, coefficient)] = other.terms.as_slice() {
            return self.multiply_by_term(monomial, coefficient, run);
        }
        if let [(monomial, coefficient)] = self.terms.as_slice() {
            return other.multiply_by_term(monomial, coefficient, run);
        }
        if self.order == MonomialOrder::Lexicographic {
            if let Some(product) = super::factor::linear_projection::try_multiply(self, other, run)?
            {
                return Ok(product);
            }
            if let Some(packing) =
                Packing::for_product(&self.terms, &other.terms, self.variable_count)
            {
                let terms = multiply_packed(&self.terms, &other.terms, &packing, run)?;
                return Ok(self.with_terms(terms));
            }
        }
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
        Ok(self.with_terms(normalize(products, self.order)))
    }

    /// The value at `point` (one value per variable).
    pub fn evaluate(&self, point: &[Integer], run: &Run) -> Result<Integer, PolynomialError> {
        if point.len() != self.variable_count {
            return Err(PolynomialError::DifferentRings);
        }
        let mut value = Integer::ZERO;
        let mut index = 0;
        while index < self.terms.len() {
            run.check()?;
            let term = evaluate_term(&self.terms[index], point, run)?;
            value = value.add(&term);
            index += 1;
        }
        Ok(value)
    }

    /// The partial derivative with respect to `x_variable`.
    pub fn derivative(
        &self,
        variable: usize,
        run: &Run,
    ) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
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
                let factor = Integer::from_u64(exponent as u64);
                terms.push((monomial, coefficient.multiply(&factor, run)?));
            }
            index += 1;
        }
        // Lowering one exponent can reorder terms under some orders.
        Ok(self.with_terms(normalize(terms, self.order)))
    }

    /// The greatest common divisor of the coefficients, non-negative.
    pub fn content(&self, run: &Run) -> Result<Integer, Interrupt> {
        let mut content = Integer::ZERO;
        let mut index = 0;
        while index < self.terms.len() {
            content = content.gcd(&self.terms[index].1, run)?;
            if content == Integer::ONE {
                break;
            }
            index += 1;
        }
        Ok(content)
    }
}

/// Appends `term * t` for every term `t` of `terms`.
fn push_products(
    products: &mut Vec<(Monomial, Integer)>,
    term: &(Monomial, Integer),
    terms: &[(Monomial, Integer)],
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
    term: &(Monomial, Integer),
    point: &[Integer],
    run: &Run,
) -> Result<Integer, PolynomialError> {
    let (monomial, coefficient) = term;
    let mut value = coefficient.clone();
    let mut variable = 0;
    while variable < point.len() {
        let exponent = monomial.exponents()[variable];
        if exponent > 0 {
            value = value.multiply(&point[variable].power(exponent, run)?, run)?;
        }
        variable += 1;
    }
    Ok(value)
}

/// In a large lexicographic sort, compute each packed key once rather
/// than traversing the exponent vectors on every comparison.
pub(super) fn sort_terms(terms: &mut [(Monomial, Integer)], order: MonomialOrder) {
    if order == MonomialOrder::Lexicographic
        && terms.len() >= 512
        && let Some(packing) = Packing::for_product(terms, &[], terms[0].0.variable_count())
    {
        terms.sort_by_cached_key(|(monomial, _)| Reverse(packing.pack(monomial)));
    } else {
        terms.sort_unstable_by(|left, right| right.0.compare(&left.0, order));
    }
}

/// Sorts terms in decreasing order, sums repeated monomials, drops zeros.
fn normalize(terms: Vec<(Monomial, Integer)>, order: MonomialOrder) -> Vec<(Monomial, Integer)> {
    let mut terms = terms;
    sort_terms(&mut terms, order);
    let mut result: Vec<(Monomial, Integer)> = Vec::with_capacity(terms.len());
    for (monomial, coefficient) in terms {
        let length = result.len();
        if length > 0 && result[length - 1].0 == monomial {
            result[length - 1].1 = result[length - 1].1.add(&coefficient);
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
    result
}

mod power;
