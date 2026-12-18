//! Factorization of machine-word integers with checkable results.

mod pratt;
mod rho;

pub use pratt::PrattCertificate;

use verin_execution::Run;

use crate::NumberTheoryError;
use crate::primality::{SMALL_PRIMES, is_prime_u64};
use rho::find_factor;

/// The prime factorization of a positive `u64`: primes in increasing order,
/// each with its positive exponent. A checker verifies it with
/// [`U64Factorization::check`]: the product equals the input and each base
/// is prime (exactly, by [`is_prime_u64`]; [`PrattCertificate`] gives an
/// independent proof per prime).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct U64Factorization {
    input: u64,
    factors: Vec<(u64, u32)>,
}

impl U64Factorization {
    /// A claimed factorization from outside, unchecked: verify it with
    /// [`U64Factorization::check`].
    pub fn from_parts(input: u64, factors: Vec<(u64, u32)>) -> U64Factorization {
        U64Factorization { input, factors }
    }

    pub fn input(&self) -> u64 {
        self.input
    }

    /// `(prime, exponent)` pairs, primes strictly increasing.
    pub fn factors(&self) -> &[(u64, u32)] {
        &self.factors
    }

    /// Whether the factorization is correct: primes strictly increasing and
    /// prime, exponents positive, and the product equal to the input.
    pub fn check(&self) -> bool {
        let mut product: u128 = 1;
        let mut previous = 1;
        let mut index = 0;
        while index < self.factors.len() {
            let (prime, exponent) = self.factors[index];
            if prime <= previous || exponent == 0 || !is_prime_u64(prime) {
                return false;
            }
            let mut step = 0;
            while step < exponent {
                product *= prime as u128;
                if product > self.input as u128 {
                    return false;
                }
                step += 1;
            }
            previous = prime;
            index += 1;
        }
        product == self.input as u128
    }
}

/// Factors `n ≥ 1` by trial division by the primes below 100, then
/// Pollard's rho method with Brent's cycle detection on what remains.
/// Zero has no factorization.
pub fn factor_u64(n: u64, run: &Run) -> Result<U64Factorization, NumberTheoryError> {
    if n == 0 {
        return Err(NumberTheoryError::FactorizationOfZero);
    }
    let mut primes: Vec<u64> = Vec::new();
    let mut remaining = n;
    let mut index = 0;
    while index < SMALL_PRIMES.len() {
        let prime = SMALL_PRIMES[index];
        while remaining.is_multiple_of(prime) {
            remaining /= prime;
            primes.push(prime);
        }
        index += 1;
    }
    let mut pending: Vec<u64> = Vec::new();
    if remaining > 1 {
        pending.push(remaining);
    }
    while let Some(value) = pending.pop() {
        if is_prime_u64(value) {
            primes.push(value);
            continue;
        }
        let factor = find_factor(value, run)?;
        pending.push(factor);
        pending.push(value / factor);
    }
    primes.sort_unstable();
    Ok(U64Factorization {
        input: n,
        factors: group(&primes),
    })
}

/// Sorted primes with repeats as `(prime, count)` pairs.
fn group(primes: &[u64]) -> Vec<(u64, u32)> {
    let mut factors: Vec<(u64, u32)> = Vec::new();
    let mut index = 0;
    while index < primes.len() {
        let prime = primes[index];
        let mut count = 0;
        while index < primes.len() && primes[index] == prime {
            count += 1;
            index += 1;
        }
        factors.push((prime, count));
    }
    factors
}
