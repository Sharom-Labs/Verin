//! Integers from their residues modulo several primes: the Chinese remainder
//! theorem, with a cheap bound for the size of a number that needs no
//! multiprecision integer.

use verin_arithmetic::{Integer, Rational};
use verin_number_theory::{Modulus, remainder_u64};

use super::super::super::lifting::reconstruct::fraction;
use super::super::pace::{Pace, Stop};

/// What one prime contributes.
struct Part {
    modulus: Modulus,
    /// The product of the other primes, as limbs.
    cofactor: Vec<u64>,
    /// Its inverse modulo the prime.
    inverse: u64,
    /// `2^(64 words) / p`, rounded down, in `words` limbs.
    fraction: Vec<u64>,
}

/// Numbers known modulo each of some primes below `2^32`.
pub(super) struct Remainders {
    parts: Vec<Part>,
    /// The product of the primes.
    pub(super) product: Integer,
    /// Half of it, rounded down.
    half: Integer,
    bits: u64,
}

impl Remainders {
    /// `words` is the precision of [`Remainders::bound`]. The primes are
    /// distinct.
    pub(super) fn new(
        primes: &[Modulus],
        words: usize,
        pace: &Pace<'_>,
    ) -> Result<Remainders, Stop> {
        let run = pace.run();
        let count = primes.len() as u64;
        pace.charge(count * (256 + 4 * (count + words as u64)))?;
        let mut product = Integer::ONE;
        for prime in primes {
            product.multiply_assign(&Integer::from_u64(prime.value()), run)?;
        }
        let one = Integer::ONE.shift_left(64 * words as u64);
        let mut parts = Vec::with_capacity(primes.len());
        for &modulus in primes {
            let prime = Integer::from_u64(modulus.value());
            let (cofactor, _) = product.divide_floor(&prime, run)?;
            let inverse = modulus
                .inverse(remainder_u64(&cofactor, modulus.value()))
                .expect("the primes are distinct");
            let (quotient, _) = one.divide_floor(&prime, run)?;
            let mut fraction = quotient.magnitude();
            fraction.resize(words, 0);
            parts.push(Part {
                modulus,
                cofactor: cofactor.magnitude(),
                inverse,
                fraction,
            });
        }
        let bits = product.bit_length();
        Ok(Remainders {
            parts,
            half: product.shift_right_toward_zero(1),
            product,
            bits,
        })
    }

    /// The number of bits of the product of the primes.
    pub(super) fn bits(&self) -> u64 {
        self.bits
    }

    /// The work of one Euclidean algorithm with numbers of this size.
    pub(super) fn work_of_euclid(&self) -> u64 {
        let limbs = 1 + self.bits / 64;
        8 * limbs * (16 + limbs)
    }

    /// An upper bound of the number of bits of the number of least absolute
    /// value with these residues; never less than the number of bits of the
    /// product less `64 words - 64`. The number divided by the product is
    /// `Σ t_i / p_i` up to an integer, with `t_i` as in the Chinese
    /// remainder theorem.
    pub(super) fn bound(
        &self,
        residues: impl Iterator<Item = u32>,
        pace: &Pace<'_>,
    ) -> Result<u64, Stop> {
        let words = self.parts.first().map_or(0, |part| part.fraction.len());
        if words == 0 {
            return Ok(self.bits);
        }
        pace.charge((self.parts.len() * (4 + words)) as u64)?;
        // Mostly few words, and there are many numbers.
        let (mut short, mut long) = ([0u64; 8], Vec::new());
        let sum = if words <= short.len() {
            &mut short[..words]
        } else {
            long.resize(words, 0);
            &mut long[..]
        };
        for (part, residue) in self.parts.iter().zip(residues) {
            let digit = part.modulus.reduce(u64::from(residue) * part.inverse);
            add_product(sum, digit, &part.fraction);
        }
        // The distance from an integer, on either side.
        if sum[words - 1] >> 63 != 0 {
            for word in sum.iter_mut() {
                *word = !*word;
            }
        }
        // Each `t_i` below 2^32 and the rounding of its fraction add an error
        // of less than 2^32, all together less than 2^63.
        sum[0] |= 1 << 63;
        let zeros = sum.iter().rev().take_while(|word| **word == 0).count();
        let top = sum[words - 1 - zeros];
        let below = 64 * zeros as u64 + u64::from(top.leading_zeros());
        // One more for the error that carries.
        Ok(self.bits + 1 - below.min(self.bits))
    }

    /// The number of least absolute value with these residues.
    pub(super) fn combine(
        &self,
        residues: impl Iterator<Item = u32>,
        pace: &Pace<'_>,
    ) -> Result<Integer, Stop> {
        let limbs = self.bits.div_ceil(64) as usize + 1;
        pace.charge((self.parts.len() * (4 + limbs)) as u64)?;
        let mut sum = vec![0u64; limbs];
        for (part, residue) in self.parts.iter().zip(residues) {
            let digit = part.modulus.reduce(u64::from(residue) * part.inverse);
            add_product(&mut sum, digit, &part.cofactor);
        }
        self.symmetric(&Integer::from_sign_and_limbs(false, sum), pace)
    }

    /// The number of least absolute value that is congruent to `value`.
    pub(super) fn symmetric(&self, value: &Integer, pace: &Pace<'_>) -> Result<Integer, Stop> {
        let (_, remainder) = value.divide_floor(&self.product, pace.run())?;
        Ok(if remainder > self.half {
            remainder.subtract(&self.product)
        } else {
            remainder
        })
    }

    /// The fraction congruent to `value`, not zero, whose numerator and
    /// denominator have at most about half of the product's bits each. There
    /// is at most one.
    pub(super) fn fraction(
        &self,
        value: &Integer,
        pace: &Pace<'_>,
    ) -> Result<Option<Rational>, Stop> {
        pace.charge(self.work_of_euclid())?;
        let run = pace.run();
        let (_, remainder) = value.divide_floor(&self.product, run)?;
        let bound = Integer::ONE.shift_left(self.bits.saturating_sub(2) / 2);
        Ok(fraction(&remainder, &self.product, &bound, run)?)
    }
}

/// `sum += factor * limbs`, modulo the size of `sum`.
fn add_product(sum: &mut [u64], factor: u64, limbs: &[u64]) {
    let mut carry = 0u64;
    let limbs = limbs.iter().copied().chain(std::iter::repeat(0));
    for (slot, limb) in sum.iter_mut().zip(limbs) {
        // At most (2^64 - 1)^2 + 2 (2^64 - 1) = 2^128 - 1.
        let total = u128::from(factor) * u128::from(limb) + u128::from(*slot) + u128::from(carry);
        *slot = total as u64;
        carry = (total >> 64) as u64;
    }
}
