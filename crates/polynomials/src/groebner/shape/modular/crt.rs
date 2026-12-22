//! Merge simultaneous CRT images in a balanced tree. Work on each large
//! piece only once instead of redividing every growing residue by each
//! subsequent word prime.

use std::ops::Range;

use verin_arithmetic::Integer;
use verin_execution::{Run, map_in_order};
use verin_number_theory::extended_gcd;

use crate::PolynomialError;
use crate::groebner::lifting::word::WideField as Field;

pub(super) struct Lift {
    pub(super) modulus: Integer,
    pub(super) values: Vec<Integer>,
}

pub(super) fn lift(images: &[(u64, Vec<u64>)], run: &Run) -> Result<Lift, PolynomialError> {
    if images.len() <= BATCH_LIMIT {
        return batch(images, run);
    }
    let (left, right) = images.split_at(images.len() / 2);
    let a = lift(left, run)?;
    let b = lift(right, run)?;
    let inv = extended_gcd(&a.modulus, &b.modulus, run)?
        .1
        .divide_floor(&b.modulus, run)?
        .1;
    let modulus = a.modulus.multiply(&b.modulus, run)?;
    let merge = |left: &[Integer], right: &[Integer]| {
        left.iter()
            .zip(right)
            .map(|(x, y)| {
                run.check()?;
                let digit = y
                    .subtract(x)
                    .multiply(&inv, run)?
                    .divide_floor(&b.modulus, run)?
                    .1;
                Ok(x.add(&a.modulus.multiply(&digit, run)?))
            })
            .collect::<Result<Vec<_>, PolynomialError>>()
    };
    let values = if a.values.len() >= 128 && images.len() >= 256 && run.threads() > 1 {
        let blocks: Vec<_> = a.values.chunks(32).zip(b.values.chunks(32)).collect();
        map_in_order(run, &blocks, |_, &(a, b)| merge(a, b))?
            .into_iter()
            .flatten()
            .collect()
    } else {
        merge(&a.values, &b.values)?
    };
    Ok(Lift { modulus, values })
}

// The sum of up to 96 products of a 58-bit cofactor digit and a 61-bit
// residue fits in u128, with room for incoming carry.
const BATCH_LIMIT: usize = 96;
const BITS: usize = 58;
const MASK: u128 = (1 << BITS) - 1;
type Part = (Vec<u128>, Vec<u128>);

// Construct the common CRT cofactors once. Within a small block the
// digit-word products can carry together at the end instead of allocating
// intermediate big integers for each coefficient at each tree level.
fn batch(images: &[(u64, Vec<u64>)], run: &Run) -> Result<Lift, PolynomialError> {
    let mut modulus = Integer::ONE;
    for &(p, _) in images {
        modulus.multiply_assign(&Integer::from_u64(p), run)?;
    }
    let chunks = (modulus.bit_length() as usize).div_ceil(BITS);
    let parts = images
        .iter()
        .map(|(p, values)| {
            let field = Field::new(*p);
            let (cofactor, _) = modulus.divide_floor(&Integer::from_u64(*p), run)?;
            let inverse = field
                .modulus
                .inverse(field.residue(&cofactor))
                .expect("distinct primes");
            let words = cofactor.magnitude_limbs();
            let cofactor = (0..(cofactor.bit_length() as usize).div_ceil(BITS))
                .map(|i| {
                    let pos = i * BITS / 64;
                    let shift = i * BITS % 64;
                    let v = u128::from(words[pos])
                        | (u128::from(words.get(pos + 1).copied().unwrap_or(0)) << 64);
                    (v >> shift) & MASK
                })
                .collect::<Vec<_>>();
            let weights = values
                .iter()
                .map(|&a| u128::from(field.multiply(a, inverse)))
                .collect::<Vec<_>>();
            Ok((cofactor, weights))
        })
        .collect::<Result<Vec<_>, PolynomialError>>()?;
    let width = images[0].1.len();
    let values = if images.len() * chunks * width >= 1_000_000 && run.threads() > 1 {
        let blocks: Vec<_> = (0..width)
            .step_by(32)
            .map(|start| start..(start + 32).min(width))
            .collect();
        map_in_order(run, &blocks, |_, block| {
            lift_block(&parts, &modulus, chunks, block.clone(), run)
        })?
        .into_iter()
        .flatten()
        .collect()
    } else {
        lift_block(&parts, &modulus, chunks, 0..width, run)?
    };
    Ok(Lift { modulus, values })
}

fn lift_block(
    parts: &[Part],
    modulus: &Integer,
    chunks: usize,
    range: Range<usize>,
    run: &Run,
) -> Result<Vec<Integer>, PolynomialError> {
    let mut sums = vec![0_u128; chunks + 1];
    let mut values = Vec::with_capacity(range.len());
    for i in range {
        run.check()?;
        sums.fill(0);
        let mut quotient = 0_u128;
        for (digits, weights) in parts {
            let w = weights[i];
            quotient += w;
            for (s, &d) in sums.iter_mut().zip(digits) {
                *s += d * w;
            }
        }
        let mut words = vec![0_u64; ((chunks + 1) * BITS).div_ceil(64)];
        let mut carry = 0;
        for (j, sum) in sums.iter().enumerate() {
            let x = sum + carry;
            carry = x >> BITS;
            let x = x & MASK;
            let pos = j * BITS / 64;
            let shift = j * BITS % 64;
            let x = x << shift;
            words[pos] |= x as u64;
            if let Some(next) = words.get_mut(pos + 1) {
                *next |= (x >> 64) as u64;
            }
        }
        debug_assert_eq!(carry, 0);
        // The true quotient differs from this estimate by at most one:
        // sum(w/p - w/2^61) < images.len() * max(2^61 - p)/2^61 < 1.
        let mut value = Integer::from_sign_and_limbs(false, words)
            .subtract(&modulus.multiply(&Integer::from_u64((quotient >> 61) as u64), run)?);
        if &value >= modulus {
            value = value.subtract(modulus);
        }
        debug_assert!(!value.is_negative() && &value < modulus);
        values.push(value);
    }
    Ok(values)
}
