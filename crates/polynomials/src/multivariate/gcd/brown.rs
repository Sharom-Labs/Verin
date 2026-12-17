//! Brown's modular gcd over the integers (Geddes, Czapor, and Labahn,
//! algorithm 7.1): gcds and cofactors modulo 63-bit primes (see
//! [`modular_gcd`]), scaled so the gcd's leading coefficient is
//! `gamma = gcd(lc a, lc b)`, combined by the Chinese remainder theorem.
//! Primes whose gcd image has a larger leading monomial are unlucky and
//! skipped; a smaller one restarts the combination. When the combined
//! images stop changing (or are far below the modulus) the candidate is
//! multiplied back; a failed check takes more primes.

use std::cmp::Ordering;

use cedar_arithmetic::Integer;
use cedar_execution::Run;
use cedar_number_theory::{Modulus, is_prime_u64, remainder_u64};

use super::modular::modular_gcd;
use crate::multivariate::modular::{ModularMultivariate, compare_lexicographic};
use crate::multivariate::variables::{divide_coefficients, leading_coefficient, scale};
use crate::{Monomial, MonomialOrder, MultivariateIntegerPolynomial, PolynomialError};

/// The search for primes starts just below 2^63.
pub(crate) const FIRST_PRIME_CANDIDATE: u64 = (1 << 63) - 1;

type Triple = (
    MultivariateIntegerPolynomial,
    MultivariateIntegerPolynomial,
    MultivariateIntegerPolynomial,
);

struct Combination {
    lead: Vec<u32>,
    modulus: Integer,
    images: [MultivariateIntegerPolynomial; 3],
}

/// `(g, a / g, b / g)` for primitive, nonconstant, lexicographic `a` and
/// `b` in all their variables; `g` primitive, sign not normalized.
pub(crate) fn brown_gcd(
    a: &MultivariateIntegerPolynomial,
    b: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<Triple, PolynomialError> {
    let count = a.variable_count();
    let left_lead = leading_coefficient(a);
    let right_lead = leading_coefficient(b);
    let gamma = left_lead.gcd(&right_lead, run)?;
    let mut candidate = FIRST_PRIME_CANDIDATE;
    let mut state: Option<Combination> = None;
    loop {
        run.check()?;
        let prime = previous_prime(&mut candidate);
        if remainder_u64(&left_lead, prime) == 0 || remainder_u64(&right_lead, prime) == 0 {
            continue;
        }
        let modulus = Modulus::new(prime).expect("a prime is a modulus");
        let left = ModularMultivariate::from_integer(a, modulus);
        let right = ModularMultivariate::from_integer(b, modulus);
        let Some((gcd, left_cofactor, right_cofactor)) = modular_gcd(&left, &right, count, run)?
        else {
            continue;
        };
        let lead = gcd.terms[0].0.clone();
        if lead.iter().all(|&exponent| exponent == 0) {
            let one = MultivariateIntegerPolynomial::constant(
                count,
                MonomialOrder::Lexicographic,
                Integer::ONE,
            );
            return Ok((one, a.clone(), b.clone()));
        }
        let gcd = gcd.scale(remainder_u64(&gamma, prime));
        let residues = [gcd, left_cofactor, right_cofactor];
        let (next, stable) = match state {
            Some(current) => match compare_lexicographic(&lead, &current.lead) {
                Ordering::Greater => {
                    state = Some(current);
                    continue;
                }
                Ordering::Less => (start(lead, prime, &residues)?, false),
                Ordering::Equal => combine_all(current, &residues, run)?,
            },
            None => (start(lead, prime, &residues)?, false),
        };
        if (stable || small(&next))
            && let Some(result) = verify(&next, a, b, &gamma, run)?
        {
            return Ok(result);
        }
        state = Some(next);
    }
}

fn start(
    lead: Vec<u32>,
    prime: u64,
    residues: &[ModularMultivariate; 3],
) -> Result<Combination, PolynomialError> {
    Ok(Combination {
        lead,
        modulus: Integer::from_u64(prime),
        images: [
            residues[0].to_symmetric_integer()?,
            residues[1].to_symmetric_integer()?,
            residues[2].to_symmetric_integer()?,
        ],
    })
}

/// Adds one prime's images; whether nothing changed.
fn combine_all(
    current: Combination,
    residues: &[ModularMultivariate; 3],
    run: &Run,
) -> Result<(Combination, bool), PolynomialError> {
    let first = combine(&current.images[0], &current.modulus, &residues[0], run)?;
    let second = combine(&current.images[1], &current.modulus, &residues[1], run)?;
    let third = combine(&current.images[2], &current.modulus, &residues[2], run)?;
    let stable =
        first == current.images[0] && second == current.images[1] && third == current.images[2];
    let prime = Integer::from_u64(residues[0].modulus.value());
    Ok((
        Combination {
            lead: current.lead,
            modulus: current.modulus.multiply(&prime, run)?,
            images: [first, second, third],
        },
        stable,
    ))
}

/// Whether every coefficient is far below half the modulus, which makes a
/// correct image likely (the check decides).
fn small(combination: &Combination) -> bool {
    let limit = combination.modulus.bit_length();
    for image in &combination.images {
        for (_, coefficient) in image.terms() {
            if coefficient.bit_length() + 16 >= limit {
                return false;
            }
        }
    }
    true
}

/// `pp(H)` and the cofactors `cont(H) * A / gamma`, if they multiply back.
fn verify(
    combination: &Combination,
    a: &MultivariateIntegerPolynomial,
    b: &MultivariateIntegerPolynomial,
    gamma: &Integer,
    run: &Run,
) -> Result<Option<Triple>, PolynomialError> {
    let [gcd, left, right] = &combination.images;
    let content = gcd.content(run)?;
    let primitive = divide_coefficients(gcd, &content, run)?;
    let left = scale(left, &content, run)?;
    let right = scale(right, &content, run)?;
    let (left, right) = match (
        divide_coefficients(&left, gamma, run),
        divide_coefficients(&right, gamma, run),
    ) {
        (Ok(left), Ok(right)) => (left, right),
        (Err(PolynomialError::NotDivisible), _) | (_, Err(PolynomialError::NotDivisible)) => {
            return Ok(None);
        }
        (Err(other), _) | (_, Err(other)) => return Err(other),
    };
    if primitive.multiply(&left, run)? != *a || primitive.multiply(&right, run)? != *b {
        return Ok(None);
    }
    Ok(Some((primitive, left, right)))
}

/// Combines an image with symmetric residues modulo `modulus` and one
/// modulo a new prime into the symmetric image modulo their product.
pub(crate) fn combine(
    image: &MultivariateIntegerPolynomial,
    modulus: &Integer,
    residues: &ModularMultivariate,
    run: &Run,
) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
    let prime = residues.modulus;
    let prime_value = prime.value();
    let Some(inverse) = prime.inverse(remainder_u64(modulus, prime_value)) else {
        return Err(PolynomialError::NotInvertible);
    };
    let product = modulus.multiply(&Integer::from_u64(prime_value), run)?;
    let (half, _) = product.divide_floor(&Integer::from_i64(2), run)?;
    let old = image.terms();
    let new = &residues.terms;
    let mut terms = Vec::with_capacity(old.len().max(new.len()));
    let mut i = 0;
    let mut j = 0;
    while i < old.len() || j < new.len() {
        let comparison = if i == old.len() {
            Ordering::Less
        } else if j == new.len() {
            Ordering::Greater
        } else {
            compare_lexicographic(old[i].0.exponents(), &new[j].0)
        };
        let (exponents, current, residue) = match comparison {
            Ordering::Greater => {
                i += 1;
                (old[i - 1].0.exponents(), old[i - 1].1.clone(), 0)
            }
            Ordering::Less => {
                j += 1;
                (new[j - 1].0.as_slice(), Integer::ZERO, new[j - 1].1)
            }
            Ordering::Equal => {
                i += 1;
                j += 1;
                (old[i - 1].0.exponents(), old[i - 1].1.clone(), new[j - 1].1)
            }
        };
        // current + modulus * t ≡ residue (mod prime).
        let difference = prime.subtract(residue, remainder_u64(&current, prime_value));
        let t = prime.multiply(difference, inverse);
        let mut value = current.add(&modulus.multiply(&Integer::from_u64(t), run)?);
        if value > half {
            value = value.subtract(&product);
        }
        if !value.is_zero() {
            terms.push((Monomial::new(exponents.to_vec()), value));
        }
    }
    MultivariateIntegerPolynomial::new(image.variable_count(), MonomialOrder::Lexicographic, terms)
}

/// The largest prime at most `candidate`, moving `candidate` below it.
pub(crate) fn previous_prime(candidate: &mut u64) -> u64 {
    while !is_prime_u64(*candidate) {
        *candidate -= 1;
    }
    let prime = *candidate;
    *candidate -= 1;
    prime
}
