//! Dense integer arithmetic for the lifted recombination.

use cedar_arithmetic::{ArithmeticError, Integer};
use cedar_execution::Run;
use cedar_polynomials::{IntegerPolynomial, PolynomialError};

use super::capacity::bounded;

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
    if !bounded(left, 33, 4096) || !bounded(right, 33, 4096) {
        return Err(PolynomialError::Undecided);
    }
    // Use the verified dense schoolbook path independently of the
    // multiplication algorithm selected by the witness producer.
    let product = left.multiply_schoolbook(right, run)?;
    if !bounded(&product, 65, 8192) {
        return Err(PolynomialError::Undecided);
    }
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
    if !bounded(f, 33, 2048) || !bounded(&candidate, 65, 4096) {
        return Err(PolynomialError::Undecided);
    }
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
/// Verify all the centered products with a single bounded-memory fold.
pub(crate) fn matches_product(
    f: &IntegerPolynomial,
    initial: &IntegerPolynomial,
    parts: &[IntegerPolynomial],
    m: &Integer,
    run: &Run,
) -> Result<bool, PolynomialError> {
    let mut product = initial.clone();
    let mut i = 0;
    while i < parts.len() {
        product = centered_product(&product, &parts[i], m, run)?;
        i += 1;
    }
    Ok(product == *f)
}

/// Replay the complete integer recombination layer after field checks.
pub(crate) fn accepts(
    f: &IntegerPolynomial,
    parts: &[IntegerPolynomial],
    m: &Integer,
    half: usize,
    run: &Run,
) -> Result<bool, PolynomialError> {
    let initial = IntegerPolynomial::constant(f.leading_coefficient());
    if !matches_product(f, &initial, parts, m, run)? {
        return Ok(false);
    }
    excludes(f, m, run, parts, &initial, half)
}
