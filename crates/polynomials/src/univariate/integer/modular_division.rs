//! Exact division of long integer polynomials by modular images.
//!
//! In a prime field that keeps the divisor's leading coefficient, division
//! is unique, so a nonzero remainder there proves that the division over
//! the integers is not exact. Otherwise the images of the quotient are
//! combined by the Chinese remainder theorem until they stop changing. The
//! candidate `q` then satisfies `a = q b` modulo the product `M` of the
//! primes. It is accepted when the coefficients of `a - q b` are bounded
//! below `M`, which proves equality, and otherwise when `q b` multiplies
//! back to `a`.

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::{Modulus, remainder_u64};

use super::IntegerPolynomial;
use super::gcd::{clearly_below_modulus, combine};
use crate::univariate::transform;
use crate::{ModularPolynomial, PolynomialError};

/// From this many coefficients in both the divisor and the quotient, the
/// images beat the quadratic division for coefficients of a few words.
const MINIMUM_LENGTH: usize = 24;

/// Combining the images costs the square of the number of primes, so wide
/// coefficients need longer operands: one coefficient more for this many bits
/// of the dividend's.
const BITS_PER_LENGTH: u64 = 14;

/// `dividend / divisor`, [`PolynomialError::NotDivisible`] when a remainder
/// or the contents prove the division inexact, or `None` to divide
/// otherwise: for short operands, or when the primes don't suffice.
pub(super) fn divide_exact(
    dividend: &IntegerPolynomial,
    divisor: &IntegerPolynomial,
    run: &Run,
) -> Result<Option<IntegerPolynomial>, PolynomialError> {
    let (length, divisor_length) = (dividend.coefficients().len(), divisor.coefficients().len());
    if divisor_length < MINIMUM_LENGTH || length < divisor_length + MINIMUM_LENGTH {
        return Ok(None);
    }
    let shorter = divisor_length.min(length - divisor_length) as u64;
    if maximum_bits(dividend) > BITS_PER_LENGTH * shorter {
        return Ok(None);
    }
    // Most wrong divisors fail at an end of the coefficient lists.
    let leading = divisor.leading_coefficient();
    let lowest = divisor.coefficient(0);
    for (part, whole) in [
        (&leading, dividend.leading_coefficient()),
        (&lowest, dividend.coefficient(0)),
    ] {
        if !part.is_zero() && !whole.divide_floor(part, run)?.1.is_zero() {
            return Err(PolynomialError::NotDivisible);
        }
    }
    // By Gauss's lemma contents multiply, so an integral quotient needs
    // the divisor's content to divide the dividend's. When it does, a
    // quotient over the rationals is integral.
    let content = divisor.content(run)?;
    if content != Integer::ONE {
        let (_, rest) = dividend.content(run)?.divide_floor(&content, run)?;
        if !rest.is_zero() {
            return Err(PolynomialError::NotDivisible);
        }
    }
    let mut image = IntegerPolynomial::zero();
    let mut modulus = Integer::ONE;
    for prime in transform::field_primes() {
        run.check()?;
        if remainder_u64(&leading, prime) == 0 {
            continue;
        }
        let Some(field) = Modulus::new(prime) else {
            continue;
        };
        let dividend_image = ModularPolynomial::from_integer_polynomial(dividend, field);
        let divisor_image = ModularPolynomial::from_integer_polynomial(divisor, field);
        let (quotient, remainder) = dividend_image.divide_with_remainder(&divisor_image, run)?;
        if !remainder.is_zero() {
            return Err(PolynomialError::NotDivisible);
        }
        let next = combine(&image, &modulus, &quotient, run)?;
        modulus = modulus.multiply(&Integer::from_u64(prime), run)?;
        let stable = next == image;
        image = next;
        if !stable && !clearly_below_modulus(&image, &modulus) {
            continue;
        }
        if is_bounded(dividend, divisor, &image, &modulus)
            || image.multiply_fast(divisor, run)? == *dividend
        {
            return Ok(Some(image));
        }
    }
    Ok(None)
}

/// Whether every coefficient of `dividend - quotient * divisor` is below
/// `modulus` in absolute value.
fn is_bounded(
    dividend: &IntegerPolynomial,
    divisor: &IntegerPolynomial,
    quotient: &IntegerPolynomial,
    modulus: &Integer,
) -> bool {
    let terms = divisor
        .coefficients()
        .len()
        .min(quotient.coefficients().len());
    let count_bits = u64::from(usize::BITS - terms.leading_zeros());
    let product_bits = maximum_bits(quotient) + maximum_bits(divisor) + count_bits;
    // Each of the two parts is below 2^widest, their difference below
    // 2^(widest + 1), and the modulus at least 2^(bit length - 1).
    product_bits.max(maximum_bits(dividend)) + 1 < modulus.bit_length()
}

fn maximum_bits(polynomial: &IntegerPolynomial) -> u64 {
    polynomial
        .coefficients()
        .iter()
        .map(Integer::bit_length)
        .max()
        .unwrap_or(0)
}
