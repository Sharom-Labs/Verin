//! Division of long polynomials by a monic one over Z/mZ, with a reciprocal
//! from Newton's iteration (von zur Gathen and Gerhard, Modern Computer
//! Algebra, section 9.1). The divisor's reversal has constant term one, so
//! its power series has an inverse for every modulus, prime or not.

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::reduce;
use crate::{IntegerPolynomial, PolynomialError};

/// Portable products of wider coefficients grow faster than linearly, which
/// costs more than the reciprocal saves.
const MAXIMUM_PORTABLE_BITS: u64 = 900;

/// Whether the reciprocal is expected to pay for its products, by
/// instruction counts of the release build.
pub(super) fn applicable(
    dividend: &IntegerPolynomial,
    divisor: &IntegerPolynomial,
    modulus: &Integer,
    run: &Run,
) -> bool {
    let degree = divisor.coefficients().len() - 1;
    let length = dividend.coefficients().len().saturating_sub(degree);
    let shorter = degree.min(length);
    if shorter < 64 {
        return false;
    }
    let bits = modulus.bit_length();
    if bits < 48 {
        // The quadratic method has one-word products here.
        return shorter >= 100;
    }
    let slot = (2 * bits).div_ceil(64) as usize;
    let limbs = shorter.saturating_mul(slot);
    let longest = degree.max(length).saturating_mul(slot);
    Integer::prefers_native_product(limbs, longest, run)
        || (bits <= MAXIMUM_PORTABLE_BITS && shorter as u64 >= 3 * bits / 10)
}

/// The remainder by a monic divisor of no larger degree, with centered
/// coefficients modulo `modulus`.
pub(super) fn remainder(
    dividend: &IntegerPolynomial,
    divisor: &IntegerPolynomial,
    modulus: &Integer,
    run: &Run,
) -> Result<IntegerPolynomial, PolynomialError> {
    let degree = divisor.coefficients().len() - 1;
    let length = dividend.coefficients().len() - degree;
    let series = reversed(divisor, length);
    let two = IntegerPolynomial::constant(Integer::from_i64(2));
    let mut reciprocal = IntegerPolynomial::constant(Integer::ONE);
    let mut precision = 1;
    while precision < length {
        run.check()?;
        precision = length.min(2 * precision);
        // With s r = 1 + e, where e vanishes to the old precision,
        // s r (2 - s r) = 1 - e^2.
        let product = low(&series, precision).multiply_fast(&reciprocal, run)?;
        let product = reduce(&low(&product, precision), modulus, run)?;
        let next = reciprocal.multiply_fast(&two.subtract(&product), run)?;
        reciprocal = reduce(&low(&next, precision), modulus, run)?;
    }
    let top = reduce(&reversed(dividend, length), modulus, run)?;
    let quotient = low(&top.multiply_fast(&reciprocal, run)?, length);
    let quotient = reduce(&quotient, modulus, run)?;
    // Reverse at the full length: the quotient's reversal may end in zeros.
    let quotient = IntegerPolynomial::new(
        (0..length)
            .rev()
            .map(|power| quotient.coefficient(power))
            .collect(),
    );
    let multiple = low(&quotient.multiply_fast(divisor, run)?, degree);
    reduce(&low(dividend, degree).subtract(&multiple), modulus, run)
}

/// The terms below `x^length`.
fn low(polynomial: &IntegerPolynomial, length: usize) -> IntegerPolynomial {
    let coefficients = polynomial.coefficients();
    IntegerPolynomial::new(coefficients[..length.min(coefficients.len())].to_vec())
}

/// The highest `length` coefficients, highest first.
fn reversed(polynomial: &IntegerPolynomial, length: usize) -> IntegerPolynomial {
    let coefficients = polynomial.coefficients().iter().rev();
    IntegerPolynomial::new(coefficients.take(length).cloned().collect())
}
