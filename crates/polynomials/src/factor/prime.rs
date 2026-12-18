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

pub(super) fn choose(input: &IntegerPolynomial, run: &Run) -> Result<Reduction, PolynomialError> {
    let mut primes = Vec::new();
    let mut factors = Vec::new();
    let mut possible = vec![true; input.coefficients().len()];
    let mut candidate = 1_u64;
    while primes.len() < 3 {
        run.check()?;
        candidate += 1;
        if !is_prime_u64(candidate) {
            continue;
        }
        let field = Modulus::new(candidate).expect("positive prime");
        let image = ModularPolynomial::from_integer_polynomial(input, field);
        if image.degree() != input.degree()
            || image.gcd_only(&image.derivative(), run)?.degree() != Some(0)
        {
            continue;
        }
        let parts = berlekamp::split(image.make_monic()?, run)?;
        primes.push(candidate);
        intersect_degrees(&mut possible, &parts, run)?;
        if factors.is_empty() || parts.len() < factors.len() {
            factors = parts;
        }
        if factors.len() == 1 || !possible[1..possible.len() - 1].contains(&true) {
            break;
        }
    }
    Ok(Reduction {
        factors,
        possible,
        primes,
    })
}
