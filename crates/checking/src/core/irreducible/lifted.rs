//! Dense integer arithmetic for the lifted recombination.

use cedar_arithmetic::{ArithmeticError, Integer};
use cedar_execution::Run;
use cedar_polynomials::{IntegerPolynomial, PolynomialError};

pub(crate) fn centered(
    polynomial: &IntegerPolynomial,
    modulus: &Integer,
    run: &Run,
) -> Result<IntegerPolynomial, ArithmeticError> {
    let input = polynomial.coefficients();
    let mut coefficients = Vec::new();
    let mut i = 0;
    while i < input.len() {
        coefficients.push(super::centered_coefficient(&input[i], modulus, run)?);
        i += 1;
    }
    Ok(IntegerPolynomial::new(coefficients))
}

pub(crate) fn centered_product(
    left: &IntegerPolynomial,
    right: &IntegerPolynomial,
    modulus: &Integer,
    run: &Run,
) -> Result<IntegerPolynomial, PolynomialError> {
    // Use the verified dense schoolbook path independently of the
    // multiplication algorithm selected by the witness producer.
    let product = left.multiply_schoolbook(right, run)?;
    Ok(centered(&product, modulus, run)?)
}

pub(crate) fn extend_and_exclude(
    f: &IntegerPolynomial,
    left: &IntegerPolynomial,
    right: &IntegerPolynomial,
    modulus: &Integer,
    run: &Run,
) -> Result<Option<IntegerPolynomial>, PolynomialError> {
    let candidate = centered_product(left, right, modulus, run)?;
    let (_, remainder) = f.pseudo_divide(&candidate, run)?;
    if remainder.is_zero() {
        return Ok(None);
    }
    Ok(Some(candidate))
}
