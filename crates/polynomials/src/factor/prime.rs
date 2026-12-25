//! Avoid bad reductions. Of the first few good primes use the one with
//! fewest factors, retaining all the degree constraints for recombination.

use super::berlekamp;
use crate::{IntegerPolynomial, ModularPolynomial, PolynomialError};
use verin_execution::Run;
use verin_number_theory::{Modulus, is_prime_u64};

#[derive(Clone)]
pub(super) struct Reduction {
    pub factors: Vec<ModularPolynomial>,
    pub possible: Vec<bool>,
    pub primes: Vec<u64>,
    pub alternatives: Vec<Vec<ModularPolynomial>>,
}

impl Reduction {
    pub fn excludes_split(&self) -> bool {
        !self.possible[1..self.possible.len() - 1].contains(&true)
    }

    fn add(&mut self, parts: Vec<ModularPolynomial>, run: &Run) -> Result<bool, PolynomialError> {
        intersect_degrees(&mut self.possible, &parts, run)?;
        if self.factors.is_empty() || parts.len() < self.factors.len() {
            let previous = std::mem::replace(&mut self.factors, parts);
            if !previous.is_empty() {
                self.alternatives.push(previous);
            }
            Ok(true)
        } else {
            self.alternatives.push(parts);
            Ok(false)
        }
    }
}

fn intersect_degrees(
    possible: &mut [bool],
    factors: &[ModularPolynomial],
    run: &Run,
) -> Result<(), PolynomialError> {
    // A fully split image permits every degree and adds no constraint.
    if factors.len() + 1 == possible.len() {
        return Ok(());
    }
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
    first: Option<ModularPolynomial>,
    run: &Run,
) -> Result<Reduction, PolynomialError> {
    choose_or_split(input, first, run, |_, _| Ok(None::<()>)).map(|(reduction, _)| reduction)
}

// An exact split makes later full-degree modular images optional. The
// callback sees only good square-free images and their degree constraints.
pub(super) fn choose_or_split<T>(
    input: &IntegerPolynomial,
    first: Option<ModularPolynomial>,
    run: &Run,
    mut trial: impl FnMut(&[ModularPolynomial], &[bool]) -> Result<Option<T>, PolynomialError>,
) -> Result<(Reduction, Option<T>), PolynomialError> {
    let mut reduction = Reduction {
        factors: Vec::new(),
        possible: vec![true; input.coefficients().len()],
        primes: Vec::new(),
        alternatives: Vec::new(),
    };
    let split = collect(input, &mut reduction, first, run, &mut trial)?;
    Ok((reduction, split))
}

pub(super) fn refine(
    input: &IntegerPolynomial,
    reduction: &mut Reduction,
    run: &Run,
) -> Result<(), PolynomialError> {
    collect(input, reduction, None, run, &mut |_, _| Ok(None::<()>)).map(|_| ())
}

fn collect<T>(
    input: &IntegerPolynomial,
    reduction: &mut Reduction,
    mut first: Option<ModularPolynomial>,
    run: &Run,
    trial: &mut impl FnMut(&[ModularPolynomial], &[bool]) -> Result<Option<T>, PolynomialError>,
) -> Result<Option<T>, PolynomialError> {
    let mut candidate = 1;
    while reduction.primes.len() < 3 {
        run.check()?;
        let image = if let Some(image) = first.take() {
            candidate = image.modulus().value();
            image
        } else {
            candidate += 1;
            if reduction.primes.contains(&candidate) || !is_prime_u64(candidate) {
                continue;
            }
            let Some(image) = good_image(input, candidate, run)? else {
                continue;
            };
            image
        };
        let parts = berlekamp::split(image.make_monic()?, run)?;
        reduction.primes.push(candidate);
        let improved = reduction.add(parts, run)?;
        let factors = &reduction.factors;
        if factors.len() == 1 || reduction.excludes_split() {
            break;
        }
        if improved
            && reduction.primes.len() < 3
            && let Some(split) = trial(factors, &reduction.possible)?
        {
            return Ok(Some(split));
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
    Ok(None)
}

// Every good image of the parent is also good for each exact divisor.
// Restrict its existing irreducible leaves to the child by division,
// rather than running Berlekamp again or a higher-precision lift first.
pub(super) fn restrict(
    input: &IntegerPolynomial,
    factors: Vec<ModularPolynomial>,
    possible: &[bool],
    primes: &[u64],
    alternatives: &[Vec<ModularPolynomial>],
    run: &Run,
) -> Result<Reduction, PolynomialError> {
    let mut reduction = Reduction {
        factors: Vec::new(),
        possible: possible[..input.coefficients().len()].to_vec(),
        primes: primes.to_vec(),
        alternatives: Vec::new(),
    };
    reduction.add(factors, run)?;
    if reduction.factors.len() == 1 {
        return Ok(reduction);
    }
    for image in alternatives {
        let mut reduced =
            ModularPolynomial::from_integer_polynomial(input, image[0].modulus()).make_monic()?;
        let mut leaves = Vec::new();
        for leaf in image {
            run.check()?;
            if leaf.degree() <= reduced.degree() {
                let (q, r) = reduced.divide_with_remainder(leaf, run)?;
                if r.is_zero() {
                    leaves.push(leaf.clone());
                    reduced = q;
                    if reduced.degree() == Some(0) {
                        break;
                    }
                }
            }
        }
        if reduced.degree() != Some(0) {
            return Err(PolynomialError::NotDivisible);
        }
        reduction.add(leaves, run)?;
        if reduction.factors.len() == 1 {
            break;
        }
    }
    Ok(reduction)
}
