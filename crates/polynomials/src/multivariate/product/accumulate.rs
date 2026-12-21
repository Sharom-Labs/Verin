//! Direct accumulation when the packed key range is small relative to the
//! number of products. The table bypasses comparison sorting and heap merges.

use verin_arithmetic::Integer;
use verin_execution::{EngineMemory, Run};

use super::{Monomial, PRODUCTS_PER_CHECK, Packing, PolynomialError, dense};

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
    let (left, left_bits) = left;
    let (right, right_bits) = right;
    let bits = left_bits
        + right_bits
        + left
            .len()
            .min(right.len())
            .next_power_of_two()
            .trailing_zeros();
    if bits > 127 {
        return Ok(None);
    }
    let first = left_min + right_min;
    if let Some(product) = dense::multiply(&left, &right, bits, first, last as usize, packing, run)?
    {
        return Ok(Some(product));
    }
    let memory = run.engine_memory();
    memory.allocate(bytes);
    let _account = Account(memory, bytes);
    run.check()?;
    let mut sums = vec![0i128; last as usize + 1];
    for (offset, a) in left {
        let sums = &mut sums[offset..];
        for chunk in right.chunks(PRODUCTS_PER_CHECK) {
            run.check()?;
            for &(slot, b) in chunk {
                sums[slot] += i128::from(a) * i128::from(b);
            }
        }
    }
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
