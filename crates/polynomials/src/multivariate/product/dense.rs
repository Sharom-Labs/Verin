//! Exact convolution when many term pairs share a small packed key range.

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::accumulate::Account;
use super::{Monomial, PRODUCTS_PER_CHECK, Packing, PolynomialError};

type Terms = Vec<(Monomial, Integer)>;

pub(super) fn multiply(
    left: &[(usize, i64)],
    right: &[(usize, i64)],
    bits: u32,
    first: u64,
    last: usize,
    packing: &Packing,
    run: &Run,
) -> Result<Option<Terms>, PolynomialError> {
    // The transforms need larger temporary buffers than direct sums.
    // Use them only when each slot replaces many individual products.
    if last >= 1 << 18 || last + 1 > left.len().saturating_mul(right.len()) / 128 {
        return Ok(None);
    }
    let width = (bits + 1).div_ceil(64) as usize;
    let bytes = 8 * (last as u64 + 1) * width as u64 * 8;
    let memory = run.engine_memory();
    let limits = run.limits();
    if limits.memory_limit.is_some_and(|limit| bytes > limit / 4)
        || limits
            .memory_limit_engine
            .is_some_and(|limit| bytes > limit.saturating_sub(memory.current()) / 4)
    {
        return Ok(None);
    }
    memory.allocate(bytes);
    let _account = Account(memory, bytes);
    let left = pack(left, width, run)?;
    let right = pack(right, width, run)?;
    let value = left.multiply(&right, run)?;
    let limbs = value.magnitude_limbs();
    let shift = width * 64 - 1;
    let mask = (1u128 << shift) - 1;
    let mut carry = false;
    let mut result = Vec::new();
    for slot in 0..=last {
        if slot.is_multiple_of(PRODUCTS_PER_CHECK) {
            run.check()?;
        }
        let word = slot * width;
        let mut digit = u128::from(limbs.get(word).copied().unwrap_or(0));
        if width == 2 {
            digit |= u128::from(limbs.get(word + 1).copied().unwrap_or(0)) << 64;
        }
        let low = (digit & mask) + u128::from(carry);
        let high = (digit >> shift) + (low >> shift);
        carry = high != 0;
        let low = (low & mask) as i128;
        let coefficient = if high == 1 {
            (low as u128 | (u128::MAX << shift)) as i128
        } else {
            low
        };
        let coefficient = if value.is_negative() {
            -coefficient
        } else {
            coefficient
        };
        if coefficient != 0 {
            result.push((
                packing.unpack(first + slot as u64),
                Integer::from_i128(coefficient),
            ));
        }
    }
    debug_assert!(!carry);
    result.reverse();
    Ok(Some(result))
}

/// Pack nonoverlapping positive and negative digits, then combine them
/// by one subtraction (which also propagates borrows across empty slots).
fn pack(terms: &[(usize, i64)], width: usize, run: &Run) -> Result<Integer, PolynomialError> {
    let len = (terms[0].0 + 1) * width;
    run.check()?;
    let mut positive = vec![0; len];
    let mut negative = vec![0; len];
    for chunk in terms.chunks(PRODUCTS_PER_CHECK) {
        run.check()?;
        for &(key, coefficient) in chunk {
            let words = if coefficient < 0 {
                &mut negative
            } else {
                &mut positive
            };
            words[key * width] = coefficient.unsigned_abs();
        }
    }
    Ok(Integer::from_sign_and_limbs(false, positive)
        .subtract(&Integer::from_sign_and_limbs(false, negative)))
}
