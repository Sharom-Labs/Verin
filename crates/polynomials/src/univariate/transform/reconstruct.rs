//! From images modulo several primes to integers, by Garner's mixed-radix
//! form of the Chinese remainder theorem (Knuth, The Art of Computer
//! Programming, volume 2, section 4.3.2).

use verin_arithmetic::Integer;
use verin_number_theory::Modulus;

use super::field::{FIELDS, Factor, Field};

/// The first `count` primes with what their combination needs.
pub(super) struct Reconstruction {
    fields: Vec<Field>,
    /// `inverses[j][i] = 1 / p_i mod p_j` for `i < j`.
    inverses: Vec<Vec<Factor>>,
    /// The product of the primes, and its half rounded down, in `count`
    /// limbs each.
    product: Vec<u64>,
    half: Vec<u64>,
}

impl Reconstruction {
    pub(super) fn new(count: usize) -> Reconstruction {
        let fields: Vec<Field> = (0..count).map(Field::new).collect();
        let mut inverses = Vec::with_capacity(count);
        for (j, field) in fields.iter().enumerate() {
            let modulus = Modulus::new(field.prime).expect("a prime is nonzero");
            let row = FIELDS[..j]
                .iter()
                .map(|&(prime, _)| {
                    // All the primes are within a factor two of each other.
                    let residue = prime.min(prime.wrapping_sub(field.prime));
                    let inverse = modulus.inverse(residue).expect("distinct primes");
                    field.factor(inverse)
                })
                .collect();
            inverses.push(row);
        }
        let mut product = vec![0; count];
        product[0] = 1;
        for field in &fields {
            multiply_add(&mut product, field.prime, 0);
        }
        let mut half = vec![0; count];
        for index in 0..count {
            let above = product.get(index + 1).copied().unwrap_or(0);
            half[index] = (product[index] >> 1) | (above << 63);
        }
        Reconstruction {
            fields,
            inverses,
            product,
            half,
        }
    }

    /// The digits `v_i < p_i` with value
    /// `v_0 + p_0 (v_1 + p_1 (v_2 + ...))` congruent to `residues[i]`
    /// modulo each `p_i`.
    pub(super) fn digits(&self, residues: &[u64], digits: &mut Vec<u64>) {
        digits.clear();
        for ((field, row), &residue) in self.fields.iter().zip(&self.inverses).zip(residues) {
            let mut value = residue;
            for (&inverse, &digit) in row.iter().zip(digits.iter()) {
                let digit = digit.min(digit.wrapping_sub(field.prime));
                let difference = if value >= digit {
                    value - digit
                } else {
                    value + field.prime - digit
                };
                value = field.scale(inverse, difference);
            }
            digits.push(value);
        }
    }

    /// The residue modulo `modulus` of the nonnegative integer with the
    /// given digits.
    pub(super) fn residue(&self, digits: &[u64], modulus: u64) -> u64 {
        let wide = u128::from(modulus);
        let mut value: u128 = 0;
        for (field, &digit) in self.fields.iter().zip(digits).rev() {
            // At most (2^64 - 1) (2^62 - 1) + 2^62 - 1, below 2^126.
            value = (value * u128::from(field.prime) + u128::from(digit)) % wide;
        }
        value as u64
    }

    /// The integer of least absolute value with the given digits.
    pub(super) fn integer(&self, digits: &[u64], limbs: &mut Vec<u64>) -> Integer {
        limbs.clear();
        limbs.resize(digits.len(), 0);
        for (field, &digit) in self.fields.iter().zip(digits).rev() {
            multiply_add(limbs, field.prime, digit);
        }
        let negative = limbs.iter().rev().gt(self.half.iter().rev());
        if negative {
            let mut borrow = false;
            for (limb, &whole) in limbs.iter_mut().zip(&self.product) {
                let (value, first) = whole.overflowing_sub(*limb);
                let (value, second) = value.overflowing_sub(u64::from(borrow));
                *limb = value;
                borrow = first || second;
            }
        }
        if let [low, high @ ..] = limbs.as_slice()
            && high.iter().all(|&limb| limb == 0)
        {
            let value = i128::from(*low);
            return Integer::from_i128(if negative { -value } else { value });
        }
        Integer::from_sign_and_limbs(negative, limbs.clone())
    }
}

/// `limbs = limbs * factor + term`, which must fit.
fn multiply_add(limbs: &mut [u64], factor: u64, term: u64) {
    let mut carry = term;
    for limb in limbs {
        let value = u128::from(*limb) * u128::from(factor) + u128::from(carry);
        *limb = value as u64;
        carry = (value >> 64) as u64;
    }
    debug_assert_eq!(carry, 0);
}
