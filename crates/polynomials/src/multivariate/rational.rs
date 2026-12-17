//! Sparse multivariate polynomials over the rationals.

use std::cmp::Ordering;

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
                let mut exponents = monomial.exponents().to_vec();
                exponents[variable] = exponent - 1;
                let factor = Rational::from_integer(Integer::from_u64(exponent as u64));
                terms.push((
                    Monomial::new(exponents),
                    coefficient.multiply(&factor, run)?,
                ));
            }
            index += 1;
        }
        // Lowering one exponent can reorder terms under some orders.
        Ok(self.with_terms(normalize(terms, self.order, run)?))
    }

    fn with_terms(&self, terms: Vec<(Monomial, Rational)>) -> MultivariateRationalPolynomial {
        MultivariateRationalPolynomial {
            variable_count: self.variable_count,
            order: self.order,
            terms,
        }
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

    fn check_ring(&self, other: &MultivariateRationalPolynomial) -> Result<(), PolynomialError> {
        if self.variable_count == other.variable_count && self.order == other.order {
            Ok(())
        } else {
            Err(PolynomialError::DifferentRings)
        }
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
