//! The primes of the modular computations, and residues modulo them.

use verin_arithmetic::Integer;
use verin_number_theory::{Modulus, is_prime_u64};

use super::super::super::sparse::Sparse;
use super::super::pace::{Pace, Stop};

/// How many primes are worked with at once.
pub(super) const LANES: usize = 4;

/// The primes between `2^31` and `2^32`, the largest first and each once,
/// that divide no coefficient of the generators.
pub(super) struct Primes<'a> {
    /// The last candidate that was tried; odd.
    last: u64,
    generators: &'a [Sparse<Integer>],
}

impl Primes<'_> {
    pub(super) fn new(generators: &[Sparse<Integer>]) -> Primes<'_> {
        Primes {
            last: (1 << 32) + 1,
            generators,
        }
    }

    /// The next prime, `None` if there is none left.
    pub(super) fn next(&mut self, pace: &Pace<'_>) -> Result<Option<Modulus>, Stop> {
        while self.last > (1 << 31) + 1 {
            self.last -= 2;
            let candidate = self.last;
            pace.charge(16)?;
            if !is_prime_u64(candidate) {
                continue;
            }
            let modulus = Modulus::new(candidate).expect("a prime is not zero");
            let mut divides = false;
            for generator in self.generators {
                pace.charge(4 * generator.len() as u64)?;
                divides |= generator
                    .coefficients
                    .iter()
                    .any(|coefficient| residue(coefficient, modulus) == 0);
            }
            if !divides {
                return Ok(Some(modulus));
            }
        }
        Ok(None)
    }

    /// The next primes, `None` if there are not enough.
    pub(super) fn batch(&mut self, pace: &Pace<'_>) -> Result<Option<[Modulus; LANES]>, Stop> {
        let mut batch = Vec::with_capacity(LANES);
        while batch.len() < LANES {
            let Some(modulus) = self.next(pace)? else {
                return Ok(None);
            };
            batch.push(modulus);
        }
        Ok(batch.try_into().ok())
    }
}

/// The residue modulo `p < 2^32`.
pub(super) fn residue(value: &Integer, modulus: Modulus) -> u32 {
    let p = modulus.value();
    if let Some(small) = value.to_i64() {
        return modulus.reduce_signed(small) as u32;
    }
    // The remainder of the digits in base 2^32, the most significant first.
    let mut remainder = 0;
    for &limb in value.magnitude_limbs().iter().rev() {
        remainder = ((remainder << 32) | (limb >> 32)) % p;
        remainder = ((remainder << 32) | (limb & u64::from(u32::MAX))) % p;
    }
    if value.is_negative() {
        remainder = modulus.negate(remainder);
    }
    remainder as u32
}
