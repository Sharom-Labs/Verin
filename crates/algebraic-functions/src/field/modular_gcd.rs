//! Greatest common divisors over a number field from their images modulo
//! primes, after Langemyr and McCallum (1989) and Encarnación (1995).
//! Euclid's algorithm over a number field swells its coefficients.

use std::cmp::Ordering;

use verin_arithmetic::Rational;

use super::{AlgebraicExtension, BaseField, Field, PrimeField, RationalField};
use crate::error::{Error, Result};
use crate::images::{Images, LARGEST_PRIME, agrees, is_prime};
use crate::polynomial::{self, Polynomial};

/// Below this degree of one argument Euclid's algorithm is short.
const SMALLEST_DEGREE: usize = 3;

/// Primes that are tried at most.
const PRIMES: usize = 200;

type Over<E> = Polynomial<Polynomial<E>>;

/// The monic greatest common divisor over `ℚ[s]/(modulus)`, or `None` to use
/// Euclid's algorithm.
///
/// The result `c` is proved. It divides both arguments, so it divides the
/// true `g`. And `deg g ≤ deg c`, by the prime that gave the degree of `c`:
/// its square-free modulus makes `ℤ₍ₚ₎[s]/(q)` integrally closed, where the
/// monic factor `g` of `a`, divided by a unit, has its coefficients; so the
/// image of `g` divides the images of `a` and `b`, and their divisor modulo
/// `p`. That one comes from Euclid's algorithm in `𝔽ₚ[s]/(q)`, a product of
/// fields, with units as leading coefficients; another prime is taken when
/// one is a zero divisor.
pub(super) fn modular_gcd(
    k: &RationalField<'_>,
    modulus: &Polynomial<Rational>,
    a: &Over<Rational>,
    b: &Over<Rational>,
) -> Result<Option<Over<Rational>>> {
    if modulus.degree_or_zero() < 2 || a.degree_or_zero().min(b.degree_or_zero()) < SMALLEST_DEGREE
    {
        return Ok(None);
    }
    let field = AlgebraicExtension::new(*k, modulus)?;
    let mut known: Option<(usize, Images)> = None;
    let mut candidate: Option<Vec<Vec<Rational>>> = None;
    let mut prime = LARGEST_PRIME + 2;
    let mut tried = 0;
    while tried < PRIMES {
        k.run().check()?;
        prime -= 2;
        if !is_prime(prime) {
            continue;
        }
        tried += 1;
        let residues = PrimeField::within(k.budget(), prime)?;
        let image = match image_of_gcd(k, &residues, modulus, a, b) {
            Ok(Some(image)) => image,
            Ok(None) | Err(Error::NotInvertible) => continue,
            Err(error) => return Err(error),
        };
        let degree = image.degree_or_zero();
        if degree == 0 {
            return Ok(Some(Polynomial::one(&field)));
        }
        // Without the leading 1.
        let entries: Vec<Vec<u64>> = image.coefficients()[..degree]
            .iter()
            .map(|c| {
                (0..modulus.degree_or_zero())
                    .map(|i| c.coefficient(&residues, i))
                    .collect()
            })
            .collect();
        match known.as_ref().map(|(known, _)| degree.cmp(known)) {
            // The degree is too high for finitely many primes.
            Some(Ordering::Greater) => continue,
            Some(Ordering::Less) | None => {
                known = Some((degree, Images::new(&entries)));
                candidate = None;
            }
            Some(Ordering::Equal) => {}
        }
        if let Some(found) = &candidate
            && agrees(k, &residues, found, &entries)?
        {
            let mut coefficients: Vec<Polynomial<Rational>> = found
                .iter()
                .map(|c| Polynomial::new(k, c.clone()))
                .collect();
            coefficients.push(field.one());
            let found = Polynomial::new(&field, coefficients);
            if polynomial::remainder(&field, a, &found)?.is_zero()
                && polynomial::remainder(&field, b, &found)?.is_zero()
            {
                return Ok(Some(found));
            }
        }
        let Some((_, images)) = known.as_mut() else {
            continue;
        };
        images.take_in(&residues, &entries)?;
        candidate = images.reconstructed(k)?;
    }
    Ok(None)
}

/// The monic divisor modulo a prime; `None` or [`Error::NotInvertible`] for
/// a prime that cannot be used.
fn image_of_gcd(
    k: &RationalField<'_>,
    residues: &PrimeField<'_>,
    modulus: &Polynomial<Rational>,
    a: &Over<Rational>,
    b: &Over<Rational>,
) -> Result<Option<Over<u64>>> {
    let image = |p: &Polynomial<Rational>| -> Result<Option<Polynomial<u64>>> {
        let mut coefficients = Vec::with_capacity(p.coefficients().len());
        for c in p.coefficients() {
            match k.image(c, residues, &[])? {
                Some(c) => coefficients.push(c),
                None => return Ok(None),
            }
        }
        Ok(Some(Polynomial::new(residues, coefficients)))
    };
    let Some(modulus) = image(modulus)? else {
        return Ok(None);
    };
    let slope = polynomial::derivative(residues, &modulus)?;
    if !polynomial::gcd(residues, &modulus, &slope)?.is_constant() {
        return Ok(None);
    }
    let ring = AlgebraicExtension::new(*residues, &modulus)?;
    let over_ring = |p: &Over<Rational>| -> Result<Option<Over<u64>>> {
        let mut coefficients = Vec::with_capacity(p.coefficients().len());
        for c in p.coefficients() {
            match image(c)? {
                Some(c) => coefficients.push(c),
                None => return Ok(None),
            }
        }
        let result = Polynomial::new(&ring, coefficients);
        // Fails when the leading coefficient is no unit.
        if result.degree() != p.degree() {
            return Ok(None);
        }
        polynomial::monic(&ring, &result).map(Some)
    };
    let (Some(a), Some(b)) = (over_ring(a)?, over_ring(b)?) else {
        return Ok(None);
    };
    polynomial::gcd(&ring, &a, &b).map(Some)
}
