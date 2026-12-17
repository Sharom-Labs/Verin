//! Primality: deterministic for `u64`, Baillie–PSW beyond.

mod integer;
mod lucas;
mod machine;

pub use integer::primality;
pub use machine::is_prime_u64;

/// What a primality test established about a number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Primality {
    /// Proven not prime: below 2, a small factor was found, a strong test
    /// failed, or the number is a square.
    NotPrime,
    /// Passed the Baillie–PSW test; not proven. See [`primality`].
    ProbablePrime,
    /// Proven prime by a deterministic test.
    Prime,
}

/// The primes below 100, used for trial division and as witnesses.
pub(crate) const SMALL_PRIMES: [u64; 25] = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
];
