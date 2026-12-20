//! CRT for many values with the same moduli. Precompute the cofactor
//! `M / p` and its inverse modulo `p`; recombine using limb multiply-adds
//! and one reduction modulo the whole product.

use verin_execution::Run;
use verin_kernel::{Error, Integer};
use verin_number_theory::{Modulus, remainder_u64};

use super::Multiplier;

pub(super) struct BatchCrt {
    product: Integer,
    midpoint: Integer,
    width: usize,
    terms: Vec<Term>,
}

struct Term {
    prime: u64,
    inverse: Multiplier,
    cofactor: Vec<u64>,
}

impl BatchCrt {
    pub(super) fn new(primes: &[u64], run: &Run) -> Result<Self, Error> {
        let mut product = Integer::ONE;
        for &prime in primes {
            product = product.multiply(&Integer::from_u64(prime), run)?;
        }
        let width = product.bit_length().div_ceil(64) as usize + 1;
        let mut terms = Vec::with_capacity(primes.len());
        for &prime in primes {
            run.check()?;
            let (cofactor, _) = product.divide_floor(&Integer::from_u64(prime), run)?;
            let modulus = Modulus::new(prime).expect("nonzero prime");
            let inverse = modulus
                .inverse(remainder_u64(&cofactor, prime))
                .expect("distinct primes are coprime");
            terms.push(Term {
                prime,
                inverse: Multiplier::new(inverse, prime),
                cofactor: cofactor.magnitude_limbs().into_owned(),
            });
        }
        Ok(Self {
            midpoint: product.shift_right_toward_zero(1),
            product,
            width,
            terms,
        })
    }

    pub(super) fn reconstruct(
        &self,
        residue: impl Fn(usize) -> u64,
        run: &Run,
    ) -> Result<Integer, Error> {
        let mut limbs = vec![0; self.width];
        for (index, term) in self.terms.iter().enumerate() {
            run.check()?;
            let weight = term.inverse.apply(residue(index), term.prime);
            add_scaled(&mut limbs, &term.cofactor, weight);
        }
        let (_, value) =
            Integer::from_sign_and_limbs(false, limbs).divide_floor(&self.product, run)?;
        if value > self.midpoint {
            Ok(value.subtract(&self.product))
        } else {
            Ok(value)
        }
    }
}

fn add_scaled(total: &mut [u64], cofactor: &[u64], weight: u64) {
    let mut carry = 0;
    let (low, high) = total.split_at_mut(cofactor.len());
    for (out, &digit) in low.iter_mut().zip(cofactor) {
        // The product and two base-2^64 digits fit in a double word.
        let sum = u128::from(digit) * u128::from(weight) + u128::from(*out) + carry;
        *out = sum as u64;
        carry = sum >> 64;
    }
    for out in high {
        if carry == 0 {
            break;
        }
        let sum = u128::from(*out) + carry;
        *out = sum as u64;
        carry = sum >> 64;
    }
    // Each term is less than M; the extra limb holds the sum of all terms.
    debug_assert_eq!(carry, 0);
}
