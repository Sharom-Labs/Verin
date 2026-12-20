//! Avoid bad reductions. Of the first few good primes use the one with
//! fewest factors, retaining all the degree constraints for recombination.

use super::berlekamp;
use crate::{IntegerPolynomial, ModularPolynomial, PolynomialError};
use verin_execution::Run;
use verin_number_theory::{Modulus, is_prime_u64};

pub(super) struct Reduction {
    pub factors: Vec<ModularPolynomial>,
    pub possible: Vec<bool>,
    pub primes: Vec<u64>,
}

fn intersect_degrees(
    possible: &mut [bool],
    factors: &[ModularPolynomial],
    run: &Run,
) -> Result<(), PolynomialError> {
    let mut sums = vec![false; possible.len()];
    sums[0] = true;
    for factor in factors {
        run.check()?;
        let degree = factor.degree().expect("nonconstant modular factor");
        for index in (degree..sums.len()).rev() {
            run.check()?;
            sums[index] |= sums[index - degree];
        }
    }
    for index in 0..possible.len() {
        run.check()?;
        possible[index] &= sums[index];
    }
    Ok(())
}

/// A cheap square-free witness. Reuse it as the first good image rather
/// than running the same modular gcd again during factorization.
pub(super) fn early_image(
    input: &IntegerPolynomial,
    run: &Run,
) -> Result<Option<ModularPolynomial>, PolynomialError> {
    for prime in [2, 3, 5, 7, 11, 13] {
        run.check()?;
        if let Some(image) = good_image(input, prime, run)? {
            return Ok(Some(image));
        }
    }
    Ok(None)
}

fn good_image(
    input: &IntegerPolynomial,
    prime: u64,
    run: &Run,
) -> Result<Option<ModularPolynomial>, PolynomialError> {
    let field = Modulus::new(prime).expect("positive prime");
    let image = ModularPolynomial::from_integer_polynomial(input, field);
    if image.degree() == input.degree()
        && image.gcd_only(&image.derivative(), run)?.degree() == Some(0)
    {
        Ok(Some(image))
    } else {
        Ok(None)
    }
}

pub(super) fn choose(
    input: &IntegerPolynomial,
    mut first: Option<ModularPolynomial>,
    run: &Run,
) -> Result<Reduction, PolynomialError> {
    let mut primes = Vec::new();
    let mut factors = Vec::new();
    let mut possible = vec![true; input.coefficients().len()];
    let mut candidate = 1_u64;
    while primes.len() < 3 {
        run.check()?;
        let image = if let Some(image) = first.take() {
            candidate = image.modulus().value();
            image
        } else {
            candidate += 1;
            if !is_prime_u64(candidate) {
                continue;
            }
            let Some(image) = good_image(input, candidate, run)? else {
                continue;
            };
            image
        };
        let parts = berlekamp::split(image.make_monic()?, run)?;
        primes.push(candidate);
        intersect_degrees(&mut possible, &parts, run)?;
        if factors.is_empty() || parts.len() < factors.len() {
            factors = parts;
        }
        if factors.len() == 1 || !possible[1..possible.len() - 1].contains(&true) {
            break;
        }
        // Two equal leaves leave just one complementary pair. At small
        // height its bounded lift is cheaper than further degree screens.
        if factors.len() == 2
            && factors[0].degree() == factors[1].degree()
            && input.coefficients().len() <= 17
            && input.coefficients().iter().all(|c| c.bit_length() <= 16)
        {
            break;
        }
    }
    Ok(Reduction {
        factors,
        possible,
        primes,
    })
}
