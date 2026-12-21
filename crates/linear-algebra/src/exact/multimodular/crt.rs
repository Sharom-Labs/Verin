//! CRT for many values with the same moduli. Precompute the cofactor
//! `M / p` and its inverse modulo `p`; recombine using limb multiply-adds
//! and one reduction modulo the whole product.

use verin_execution::Run;
use verin_kernel::{Error, Integer};
use verin_number_theory::{Modulus, remainder_u64};

use super::Multiplier;

pub(crate) struct BatchCrt {
    product: Integer,
    midpoint: Integer,
    width: usize,
    terms: Vec<Term>,
}

struct Term {
    modulus: u64,
    inverse: Multiplier,
    cofactor: Vec<u64>,
    residues: Residues,
}

// Compose pairs of small images in one machine word before using any
// long cofactors. A pair needs one short CRT, and only one long addmul.
enum Residues {
    Single(usize),
    Pair {
        index: usize,
        p: u64,
        q: u64,
        inverse: u64,
    },
}

impl Residues {
    fn combine(&self, residue: &impl Fn(usize) -> u64) -> u64 {
        match *self {
            Self::Single(index) => residue(index),
            Self::Pair {
                index,
                p,
                q,
                inverse,
            } => {
                let a = residue(index);
                let b = residue(index + 1);
                let difference = (b + q - a % q) % q;
                a + p * ((difference * inverse) % q)
            }
        }
    }
}

impl BatchCrt {
    pub(crate) fn new(primes: &[u64], run: &Run) -> Result<Self, Error> {
        let mut product = Integer::ONE;
        for &prime in primes {
            product = product.multiply(&Integer::from_u64(prime), run)?;
        }
        let width = product.bit_length().div_ceil(64) as usize + 1;
        let mut terms = Vec::with_capacity(primes.len());
        let mut index = 0;
        while index < primes.len() {
            run.check()?;
            let p = primes[index];
            let (value, residues) = if let Some(&q) = primes.get(index + 1)
                && p < 1 << 31
                && q < 1 << 31
            {
                let inverse = Modulus::new(q)
                    .expect("nonzero prime")
                    .inverse(p % q)
                    .expect("distinct primes");
                let residues = Residues::Pair {
                    index,
                    p,
                    q,
                    inverse,
                };
                index += 2;
                (p * q, residues)
            } else {
                let residues = Residues::Single(index);
                index += 1;
                (p, residues)
            };
            let (cofactor, _) = product.divide_floor(&Integer::from_u64(value), run)?;
            let modulus = Modulus::new(value).expect("nonzero modulus");
            let inverse = modulus
                .inverse(remainder_u64(&cofactor, value))
                .expect("disjoint products of primes are coprime");
            terms.push(Term {
                modulus: value,
                inverse: Multiplier::new(inverse, value),
                cofactor: cofactor.magnitude_limbs().into_owned(),
                residues,
            });
        }
        Ok(Self {
            midpoint: product.shift_right_toward_zero(1),
            product,
            width,
            terms,
        })
    }

    pub(crate) fn reconstruct(
        &self,
        residue: impl Fn(usize) -> u64,
        run: &Run,
    ) -> Result<Integer, Error> {
        let mut limbs = vec![0; self.width];
        for term in &self.terms {
            run.check()?;
            let weight = term
                .inverse
                .apply(term.residues.combine(&residue), term.modulus);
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
