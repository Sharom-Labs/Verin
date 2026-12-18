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
struct Exclusion<'a> {
    f: &'a IntegerPolynomial,
    m: &'a Integer,
    run: &'a Run,
}

impl super::traversal::Recombination<IntegerPolynomial, PolynomialError> for Exclusion<'_> {
    fn check(&self) -> Result<(), PolynomialError> {
        self.run.check()?;
        Ok(())
    }

    fn degree(&self, p: &IntegerPolynomial) -> usize {
        p.degree().unwrap_or(0)
    }

    fn extend_and_exclude(
        &self,
        product: &IntegerPolynomial,
        part: &IntegerPolynomial,
    ) -> Result<Option<IntegerPolynomial>, PolynomialError> {
        extend_and_exclude(self.f, product, part, self.m, self.run)
    }
}

pub(crate) fn excludes(
    f: &IntegerPolynomial,
    m: &Integer,
    run: &Run,
    parts: &[IntegerPolynomial],
    initial: &IntegerPolynomial,
    half: usize,
) -> Result<bool, PolynomialError> {
    super::traversal::excludes(&Exclusion { f, m, run }, parts, initial, half, 0)
}
