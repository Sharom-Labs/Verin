//! Direct accumulation when the packed key range is small relative to the
//! number of products. The table bypasses comparison sorting and heap merges.

use verin_arithmetic::Integer;
use verin_execution::{EngineMemory, Run};

use super::{Monomial, PRODUCTS_PER_CHECK, Packing, PolynomialError};

pub(super) fn multiply(
    left: &[(Monomial, Integer)],
    right: &[(Monomial, Integer)],
    left_keys: &[u64],
    right_keys: &[u64],
    packing: &Packing,
    run: &Run,
) -> Result<Option<Vec<(Monomial, Integer)>>, PolynomialError> {
    let products = left.len().saturating_mul(right.len());
    if products < (1 << 18) {
        return Ok(None);
    }
    // Input keys decrease. Translate both factors by their smallest key;
    // the translated keys still add to a unique slot for each product.
    let left_min = left_keys[left_keys.len() - 1];
    let right_min = right_keys[right_keys.len() - 1];
    let last = (left_keys[0] - left_min) + (right_keys[0] - right_min);
    // At most 256 MiB; do not scan a huge range for a sparse product.
    if last >= (1 << 24) || last as usize >= products / 8 {
        return Ok(None);
    }
    let bytes = (last + 1) * size_of::<i128>() as u64;
    let limits = run.limits();
    if limits.memory_limit.is_some_and(|limit| bytes > limit / 4)
        || limits
            .memory_limit_engine
            .is_some_and(|limit| bytes > limit.saturating_sub(run.engine_memory().current()) / 4)
    {
        return Ok(None);
    }
    // At one key each left (or right) term can match at most once.
    let Some((left, right)) =
        small_terms(left, left_keys, left_min).zip(small_terms(right, right_keys, right_min))
    else {
        return Ok(None);
    };
    let (mut left, left_bits) = left;
    let (right, right_bits) = right;
    if left_bits
        + right_bits
        + left
            .len()
            .min(right.len())
            .next_power_of_two()
            .trailing_zeros()
        > 127
    {
        return Ok(None);
    }
    let memory = run.engine_memory();
    memory.allocate(bytes);
    let _account = Account(memory, bytes);
    run.check()?;
    let mut sums = vec![0i128; last as usize + 1];
    if let Some((differing, count)) = few_differences(&left, &right) {
        let differing = &differing[..count];
        let mut exceptions = [0; MAX_EXCEPTIONS];
        for (&index, saved) in differing.iter().zip(&mut exceptions) {
            *saved = std::mem::take(&mut left[index].1);
        }
        // A doubled off-diagonal term is two original term products,
        // so the same per-slot absolute bound still applies.
        for (index, &(offset, a)) in left.iter().enumerate() {
            if a != 0 {
                sums[offset + offset] += i128::from(a) * i128::from(a);
                add_row::<true>(&mut sums[offset..], a, &left[..index], run)?;
            }
        }
        for (&index, a) in differing.iter().zip(exceptions) {
            let (offset, _) = left[index];
            // Left exceptions interact with the entire right side; right
            // exceptions interact with just the common left side.
            add_row::<false>(&mut sums[offset..], a, &right, run)?;
            let (offset, a) = right[index];
            add_row::<false>(&mut sums[offset..], a, &left, run)?;
        }
    } else {
        for (offset, a) in left {
            add_row::<false>(&mut sums[offset..], a, &right, run)?;
        }
    }
    let first = left_min + right_min;
    let mut terms = Vec::new();
    for (slot, sum) in sums.into_iter().enumerate().rev() {
        if slot.is_multiple_of(PRODUCTS_PER_CHECK) {
            run.check()?;
        }
        if sum != 0 {
            terms.push((packing.unpack(first + slot as u64), Integer::from_i128(sum)));
        }
    }
    Ok(Some(terms))
}

#[inline]
fn add_row<const DOUBLE: bool>(
    sums: &mut [i128],
    factor: i64,
    row: &[(usize, i64)],
    run: &Run,
) -> Result<(), PolynomialError> {
    for chunk in row.chunks(PRODUCTS_PER_CHECK) {
        run.check()?;
        for &(slot, b) in chunk {
            let product = i128::from(factor) * i128::from(b);
            sums[slot] += if DOUBLE { 2 * product } else { product };
        }
    }
    Ok(())
}

const MAX_EXCEPTIONS: usize = 4;

/// A common translated support makes every off-diagonal pair of common
/// terms appear twice. Keep the exception list on the stack, and give up
/// after a few differences.
fn few_differences(
    left: &[(usize, i64)],
    right: &[(usize, i64)],
) -> Option<([usize; MAX_EXCEPTIONS], usize)> {
    if left.len() != right.len() {
        return None;
    }
    let mut indices = [0; MAX_EXCEPTIONS];
    let mut count = 0;
    for (i, (&(left_key, a), &(right_key, b))) in left.iter().zip(right).enumerate() {
        if left_key != right_key {
            return None;
        }
        if a != b {
            *indices.get_mut(count)? = i;
            count += 1;
        }
    }
    Some((indices, count))
}

type SmallTerms = (Vec<(usize, i64)>, u32);

fn small_terms(terms: &[(Monomial, Integer)], keys: &[u64], first: u64) -> Option<SmallTerms> {
    let mut bits = 0;
    let mut result = Vec::with_capacity(terms.len());
    for ((_, a), &key) in terms.iter().zip(keys) {
        let a = a.to_i64()?;
        bits = bits.max(u64::BITS - a.unsigned_abs().leading_zeros());
        result.push(((key - first) as usize, a));
    }
    Some((result, bits))
}

pub(super) struct Account<'a>(pub(super) &'a EngineMemory, pub(super) u64);

impl Drop for Account<'_> {
    fn drop(&mut self) {
        self.0.release(self.1);
    }
}
