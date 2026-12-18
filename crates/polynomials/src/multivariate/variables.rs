//! Choosing and reordering variables, and small helpers on integer
//! polynomials shared by the gcd and factorization searches.

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::{Monomial, MonomialOrder, MultivariateIntegerPolynomial};
use crate::PolynomialError;

/// The degree of `polynomial` in each variable.
pub(crate) fn degrees(polynomial: &MultivariateIntegerPolynomial) -> Vec<u32> {
    let mut result = vec![0; polynomial.variable_count()];
    for (monomial, _) in polynomial.terms() {
        let exponents = monomial.exponents();
        let mut index = 0;
        while index < result.len() {
            result[index] = result[index].max(exponents[index]);
            index += 1;
        }
    }
    result
}

/// The polynomial in the variables `chosen` (new variable `i` is old
/// variable `chosen[i]`), lexicographic. Other variables must be absent.
pub(crate) fn select_variables(
    polynomial: &MultivariateIntegerPolynomial,
    chosen: &[usize],
) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
    let mut terms = Vec::with_capacity(polynomial.terms().len());
    for (monomial, coefficient) in polynomial.terms() {
        let mut exponents = Vec::with_capacity(chosen.len());
        for &variable in chosen {
            exponents.push(monomial.exponents()[variable]);
        }
        terms.push((Monomial::new(exponents), coefficient.clone()));
    }
    MultivariateIntegerPolynomial::new(chosen.len(), MonomialOrder::Lexicographic, terms)
}

/// The inverse of [`select_variables`]: back to `variable_count`
/// variables in `order`.
pub(crate) fn restore_variables(
    polynomial: &MultivariateIntegerPolynomial,
    chosen: &[usize],
    variable_count: usize,
    order: MonomialOrder,
) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
    let mut terms = Vec::with_capacity(polynomial.terms().len());
    for (monomial, coefficient) in polynomial.terms() {
        let mut exponents = vec![0; variable_count];
        let mut index = 0;
        while index < chosen.len() {
            exponents[chosen[index]] = monomial.exponents()[index];
            index += 1;
        }
        terms.push((Monomial::new(exponents), coefficient.clone()));
    }
    MultivariateIntegerPolynomial::new(variable_count, order, terms)
}

/// Every coefficient divided exactly by `divisor` (nonzero).
pub(crate) fn divide_coefficients(
    polynomial: &MultivariateIntegerPolynomial,
    divisor: &Integer,
    run: &Run,
) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
    if *divisor == Integer::ONE {
        return Ok(polynomial.clone());
    }
    let mut terms = Vec::with_capacity(polynomial.terms().len());
    for (monomial, coefficient) in polynomial.terms() {
        let (quotient, rest) = coefficient.divide_floor(divisor, run)?;
        if !rest.is_zero() {
            return Err(PolynomialError::NotDivisible);
        }
        terms.push((monomial.clone(), quotient));
    }
    MultivariateIntegerPolynomial::new(polynomial.variable_count(), polynomial.order(), terms)
}

/// Every coefficient multiplied by `factor`.
pub(crate) fn scale(
    polynomial: &MultivariateIntegerPolynomial,
    factor: &Integer,
    run: &Run,
) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
    if *factor == Integer::ONE {
        return Ok(polynomial.clone());
    }
    let one = Monomial::one(polynomial.variable_count());
    polynomial.multiply_by_term(&one, factor, run)
}

/// Whether no variable occurs (zero included).
pub(crate) fn is_constant(polynomial: &MultivariateIntegerPolynomial) -> bool {
    polynomial.total_degree().unwrap_or(0) == 0
}

/// The coefficient of the leading term (zero for zero).
pub(crate) fn leading_coefficient(polynomial: &MultivariateIntegerPolynomial) -> Integer {
    polynomial
        .leading_term()
        .map_or(Integer::ZERO, |term| term.1.clone())
}

/// The largest absolute value of a coefficient.
pub(crate) fn height(polynomial: &MultivariateIntegerPolynomial) -> Integer {
    let mut largest = Integer::ZERO;
    for (_, coefficient) in polynomial.terms() {
        let magnitude = coefficient.abs();
        if magnitude > largest {
            largest = magnitude;
        }
    }
    largest
}
