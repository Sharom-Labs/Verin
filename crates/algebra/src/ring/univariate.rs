//! The univariate fast path: polynomials in one variable go to the core's
//! dense polynomials and its modular algorithms.

use verin_polynomials::{IntegerPolynomial as DensePolynomial, Monomial, MonomialOrder};

use super::IntegerPolynomial;

/// The only variable the polynomials use, if they use exactly one between
/// them; `None` for several or none.
pub(crate) fn only_variable(polynomials: &[&IntegerPolynomial]) -> Option<usize> {
    let mut found = None;
    for polynomial in polynomials {
        for (monomial, _) in polynomial.terms() {
            for (index, &exponent) in monomial.exponents().iter().enumerate() {
                if exponent == 0 {
                    continue;
                }
                match found {
                    None => found = Some(index),
                    Some(other) if other != index => return None,
                    Some(_) => {}
                }
            }
        }
    }
    found
}

/// `polynomial` (in variable `index` only) as a dense polynomial.
pub(crate) fn as_univariate(
    polynomial: &IntegerPolynomial,
    index: usize,
) -> Result<DensePolynomial, verin_kernel::Error> {
    let degree = polynomial
        .terms()
        .first()
        .map_or(0, |(monomial, _)| monomial.exponents()[index] as usize);
    let mut coefficients =
        vec![verin_kernel::Integer::ZERO; dense_len(degree, polynomial.terms().len())?];
    for (monomial, coefficient) in polynomial.terms() {
        coefficients[monomial.exponents()[index] as usize] = coefficient.clone();
    }
    Ok(DensePolynomial::new(coefficients))
}

/// A dense polynomial as a polynomial in variable `index` of `count`.
pub(crate) fn from_univariate(
    count: usize,
    index: usize,
    dense: &DensePolynomial,
) -> IntegerPolynomial {
    let mut terms = Vec::with_capacity(dense.coefficients().len());
    for (power, coefficient) in dense.coefficients().iter().enumerate() {
        if coefficient.is_zero() {
            continue;
        }
        let mut exponents = vec![0; count];
        exponents[index] = power as u32;
        terms.push((Monomial::new(exponents), coefficient.clone()));
    }
    IntegerPolynomial::new(count, MonomialOrder::Lexicographic, terms)
        .unwrap_or_else(|_| IntegerPolynomial::zero(count, MonomialOrder::Lexicographic))
}

/// Operations which explicitly require a dense representation (partial
/// fractions and Bézout witnesses) must not undo the sparse core's bound.
pub(super) fn dense_len(degree: usize, terms: usize) -> Result<usize, verin_kernel::Error> {
    if degree < 16_384 || (degree < 1_048_576 && degree < terms.saturating_mul(32)) {
        Ok(degree + 1)
    } else {
        Err(crate::error::from_polynomial(
            verin_polynomials::PolynomialError::Undecided,
        ))
    }
}
