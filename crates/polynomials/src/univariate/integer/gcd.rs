//! Greatest common divisors over the integers by the modular method
//! (Brown 1971; Geddes, Czapor, and Labahn, Algorithms for Computer
//! Algebra, section 7.4): gcds modulo 63-bit primes, combined by the
//! Chinese remainder theorem, confirmed by exact division. The confirming
//! divisions give the cofactors, so the result multiplies back.

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::{Modulus, remainder_u64};

use super::IntegerPolynomial;
use super::packed_gcd::Gcd;
use crate::primes::{FIRST_PRIME_CANDIDATE, previous_prime};
use crate::univariate::transform;
use crate::{ModularPolynomial, PolynomialError};

impl IntegerPolynomial {
    /// `(g, self / g, other / g)` with `g` the greatest common divisor,
    /// normalized to a positive leading coefficient. When both are zero, `g`
    /// and both cofactors are zero (`0 = 0 * 0` still multiplies back).
    pub fn gcd(
        &self,
        other: &IntegerPolynomial,
        run: &Run,
    ) -> Result<(IntegerPolynomial, IntegerPolynomial, IntegerPolynomial), PolynomialError> {
        if self.is_zero() && other.is_zero() {
            let zero = IntegerPolynomial::zero();
            return Ok((zero.clone(), zero.clone(), zero));
        }
        if self.is_zero() || other.is_zero() {
            let nonzero = if self.is_zero() { other } else { self };
            let sign = if nonzero.leading_coefficient().is_negative() {
                Integer::from_i64(-1)
            } else {
                Integer::ONE
            };
            let gcd = nonzero.scale(&sign, run)?;
            let unit = IntegerPolynomial::constant(sign);
            return Ok(if self.is_zero() {
                (gcd, IntegerPolynomial::zero(), unit)
            } else {
                (gcd, unit, IntegerPolynomial::zero())
            });
        }
        let left_content = self.content(run)?;
        let right_content = other.content(run)?;
        let content = left_content.gcd(&right_content, run)?;
        let left = self.divide_coefficients(&left_content, run)?;
        let right = other.divide_coefficients(&right_content, run)?;
        let left_scale = exact_quotient(&left_content, &content, run)?;
        let right_scale = exact_quotient(&right_content, &content, run)?;
        let (primitive_gcd, left_cofactor, right_cofactor) =
            match super::packed_gcd::try_gcd(&left, &right, run)? {
                Some(answer) => answer,
                None => primitive_gcd(&left, &right, run)?,
            };
        Ok((
            primitive_gcd.scale(&content, run)?,
            left_cofactor.scale(&left_scale, run)?,
            right_cofactor.scale(&right_scale, run)?,
        ))
    }
}

fn exact_quotient(
    dividend: &Integer,
    divisor: &Integer,
    run: &Run,
) -> Result<Integer, PolynomialError> {
    let (quotient, _) = dividend.divide_floor(divisor, run)?;
    Ok(quotient)
}

/// The gcd of two nonzero primitive polynomials, primitive with a positive
/// leading coefficient, and the cofactors from the confirming divisions.
fn primitive_gcd(
    left: &IntegerPolynomial,
    right: &IntegerPolynomial,
    run: &Run,
) -> Result<Gcd, PolynomialError> {
    let coprime = || {
        let one = IntegerPolynomial::constant(Integer::ONE);
        (one, left.clone(), right.clone())
    };
    if left.degree() == Some(0) || right.degree() == Some(0) {
        return Ok(coprime());
    }
    let left_leading = left.leading_coefficient();
    let right_leading = right.leading_coefficient();
    // The true gcd's leading coefficient divides gamma, so images are scaled
    // to leading coefficient gamma and combine consistently.
    let gamma = left_leading.gcd(&right_leading, run)?;
    // First the primes whose fields have their own transforms.
    let mut fields = transform::field_primes();
    let mut candidate = FIRST_PRIME_CANDIDATE;
    // The combined image (symmetric residues), its modulus, and its degree.
    let mut image = IntegerPolynomial::zero();
    let mut image_modulus = Integer::ONE;
    let mut image_degree = usize::MAX;
    loop {
        run.check()?;
        let prime = match fields.next() {
            Some(prime) => prime,
            None => previous_prime(&mut candidate),
        };
        if remainder_u64(&left_leading, prime) == 0 || remainder_u64(&right_leading, prime) == 0 {
            continue;
        }
        let modulus = match Modulus::new(prime) {
            Some(modulus) => modulus,
            None => continue,
        };
        let left_image = ModularPolynomial::from_integer_polynomial(left, modulus);
        let right_image = ModularPolynomial::from_integer_polynomial(right, modulus);
        let modular_gcd = left_image.gcd_only(&right_image, run)?;
        let degree = modular_gcd.degree().unwrap_or(0);
        if degree == 0 {
            return Ok(coprime());
        }
        if degree > image_degree {
            // An unlucky prime: its image has extra common factors.
            continue;
        }
        let scaled = modular_gcd.scale(remainder_u64(&gamma, prime));
        let previous = image.clone();
        if degree < image_degree {
            // Every earlier prime was unlucky.
            image = scaled.to_symmetric_integer_polynomial();
            image_modulus = Integer::from_u64(prime);
            image_degree = degree;
        } else {
            image = combine(&image, &image_modulus, &scaled, run)?;
            image_modulus = image_modulus.multiply(&Integer::from_u64(prime), run)?;
        }
        if image == previous || clearly_below_modulus(&image, &image_modulus) {
            let mut candidate_gcd = image.primitive_part(run)?;
            if candidate_gcd.leading_coefficient().is_negative() {
                candidate_gcd = candidate_gcd.negate();
            }
            if let Some(left_cofactor) = quotient(left, &candidate_gcd, run)?
                && let Some(right_cofactor) = quotient(right, &candidate_gcd, run)?
            {
                return Ok((candidate_gcd, left_cofactor, right_cofactor));
            }
        }
    }
}

/// Whether every coefficient is far below half the modulus, which makes a
/// stable image likely (the exact divisions decide).
pub(super) fn clearly_below_modulus(image: &IntegerPolynomial, modulus: &Integer) -> bool {
    let mut bits = 0;
    let mut index = 0;
    while index < image.coefficients().len() {
        bits = bits.max(image.coefficients()[index].bit_length());
        index += 1;
    }
    bits + 16 < modulus.bit_length()
}

/// `dividend / divisor`, or `None` when the division is not exact.
fn quotient(
    dividend: &IntegerPolynomial,
    divisor: &IntegerPolynomial,
    run: &Run,
) -> Result<Option<IntegerPolynomial>, PolynomialError> {
    match dividend.divide_exact_fast(divisor, run) {
        Ok(quotient) => Ok(Some(quotient)),
        Err(PolynomialError::NotDivisible) => Ok(None),
        Err(error) => Err(error),
    }
}

/// Combines an image modulo `modulus` (symmetric residues) with an image
/// modulo a new prime into the symmetric image modulo their product.
pub(super) fn combine(
    image: &IntegerPolynomial,
    modulus: &Integer,
    residues: &ModularPolynomial,
    run: &Run,
) -> Result<IntegerPolynomial, PolynomialError> {
    let prime = residues.modulus();
    let prime_value = prime.value();
    let modulus_residue = remainder_u64(modulus, prime_value);
    let Some(inverse) = prime.inverse(modulus_residue) else {
        return Err(PolynomialError::NotInvertible);
    };
    let product = modulus.multiply(&Integer::from_u64(prime_value), run)?;
    let half = exact_quotient(&product, &Integer::from_i64(2), run)?;
    let length = image
        .coefficients()
        .len()
        .max(residues.coefficients().len());
    let mut coefficients = Vec::with_capacity(length);
    let mut index = 0;
    while index < length {
        let current = image.coefficient(index);
        // current + modulus * t ≡ residue (mod prime).
        let difference = prime.subtract(
            residues.coefficient(index),
            remainder_u64(&current, prime_value),
        );
        index += 1;
        if difference == 0 {
            coefficients.push(current);
            continue;
        }
        let t = prime.multiply(difference, inverse);
        let mut value = current.add(&modulus.multiply(&Integer::from_u64(t), run)?);
        if value > half {
            value = value.subtract(&product);
        }
        coefficients.push(value);
    }
    Ok(IntegerPolynomial::new(coefficients))
}
