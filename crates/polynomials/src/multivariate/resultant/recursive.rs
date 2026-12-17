//! A polynomial read in one main variable: dense coefficients, lowest
//! degree first, each a polynomial in the other variables (the main
//! variable's exponent zeroed, the variable count kept). The zero
//! polynomial has no coefficients; otherwise the last one is nonzero.

use cedar_arithmetic::Integer;
use cedar_execution::Run;

use crate::multivariate::exact_division::divide_exactly;
use crate::{Monomial, MultivariateIntegerPolynomial as Polynomial, PolynomialError};

pub(crate) type Coefficients = Vec<Polynomial>;

/// `polynomial` as coefficients in `x_variable`.
pub(crate) fn split(polynomial: &Polynomial, variable: usize) -> Coefficients {
    let count = polynomial.variable_count();
    let order = polynomial.order();
    let mut buckets: Vec<Vec<(Monomial, Integer)>> = Vec::new();
    for (monomial, coefficient) in polynomial.terms() {
        let power = monomial.exponents()[variable] as usize;
        if buckets.len() <= power {
            buckets.resize(power + 1, Vec::new());
        }
        let mut exponents = monomial.exponents().to_vec();
        exponents[variable] = 0;
        buckets[power].push((Monomial::new(exponents), coefficient.clone()));
    }
    let mut coefficients = Vec::with_capacity(buckets.len());
    for terms in buckets {
        // Zeroing one exponent keeps lexicographic order only when the
        // variable is the first; other orders need sorting.
        coefficients.push(Polynomial::new(count, order, terms).expect("same ring"));
    }
    coefficients
}

/// The inverse of [`split`].
pub(crate) fn join(
    coefficients: &[Polynomial],
    variable: usize,
    template: &Polynomial,
) -> Polynomial {
    let mut terms = Vec::new();
    let mut power = 0;
    while power < coefficients.len() {
        for (monomial, coefficient) in coefficients[power].terms() {
            let mut exponents = monomial.exponents().to_vec();
            exponents[variable] = power as u32;
            terms.push((Monomial::new(exponents), coefficient.clone()));
        }
        power += 1;
    }
    Polynomial::new(template.variable_count(), template.order(), terms).expect("same ring")
}

/// The degree in the main variable; `None` for zero.
pub(crate) fn degree(coefficients: &[Polynomial]) -> Option<usize> {
    coefficients.len().checked_sub(1)
}

/// Drops zero leading coefficients.
pub(crate) fn trim(coefficients: &mut Coefficients) {
    while coefficients.last().is_some_and(Polynomial::is_zero) {
        coefficients.pop();
    }
}

pub(crate) fn leading(coefficients: &[Polynomial]) -> &Polynomial {
    coefficients.last().expect("nonzero polynomial")
}

/// Whether `polynomial` is the constant one.
pub(crate) fn is_one(polynomial: &Polynomial) -> bool {
    matches!(polynomial.terms(), [(monomial, coefficient)]
        if monomial.total_degree() == 0 && *coefficient == Integer::ONE)
}

/// Every coefficient times `factor` (a polynomial in the other variables).
pub(crate) fn scale(
    coefficients: &[Polynomial],
    factor: &Polynomial,
    run: &Run,
) -> Result<Coefficients, PolynomialError> {
    if is_one(factor) {
        return Ok(coefficients.to_vec());
    }
    let mut result = Vec::with_capacity(coefficients.len());
    for coefficient in coefficients {
        result.push(coefficient.multiply(factor, run)?);
    }
    trim(&mut result);
    Ok(result)
}

/// Every coefficient divided exactly by `divisor`; `NotDivisible` if one
/// does not divide.
pub(crate) fn divide(
    coefficients: &[Polynomial],
    divisor: &Polynomial,
    run: &Run,
) -> Result<Coefficients, PolynomialError> {
    if is_one(divisor) {
        return Ok(coefficients.to_vec());
    }
    let mut result = Vec::with_capacity(coefficients.len());
    for coefficient in coefficients {
        if coefficient.is_zero() {
            result.push(coefficient.clone());
            continue;
        }
        match divide_exactly(coefficient, divisor, run)? {
            Some(quotient) => result.push(quotient),
            None => return Err(PolynomialError::NotDivisible),
        }
    }
    Ok(result)
}

/// `base ** exponent` by repeated squaring.
pub(crate) fn power(
    base: &Polynomial,
    exponent: usize,
    run: &Run,
) -> Result<Polynomial, PolynomialError> {
    let mut result = Polynomial::constant(base.variable_count(), base.order(), Integer::ONE);
    let mut square = base.clone();
    let mut remaining = exponent;
    while remaining > 0 {
        if remaining & 1 == 1 {
            result = result.multiply(&square, run)?;
        }
        remaining >>= 1;
        if remaining > 0 {
            square = square.multiply(&square, run)?;
        }
    }
    Ok(result)
}
