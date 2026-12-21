//! The product of two integer polynomials in lexicographic order with
//! packed exponents (see [`packed`](super::packed)). Up to
//! [`SORTED_PRODUCTS`] term products, the products' keys (with the terms'
//! positions) are sorted as machine words and summed in order; beyond, the
//! products are merged in decreasing order by Johnson's heap (Johnson 1974,
//! in the form of Monagan and Pearce 2007), which needs memory for one
//! entry per row instead of one per product. Measured on SymPy's
//! subresultant benchmarks (2026-12-17), sorting was 1 to 12% fewer
//! instructions than the heap and up to 2.4x faster in wall time at these
//! sizes (the heap's branches mispredict). Coefficient sums stay in `i128`
//! until a product or a sum leaves it. Bounded key ranges can instead use
//! direct accumulation, either over the whole range or in disjoint bands
//! of low exponent fields.
//!
//! Otherwise, from [`PARALLEL_MINIMUM_PRODUCTS`] term products, the rows of the left
//! factor are split into chunks of about [`SORTED_PRODUCTS`] products each
//! (by the factors' sizes alone, never by the thread count), the chunks are
//! multiplied by sorting, in parallel when the run has threads
//! (`map_in_order`), and the partial products are merged by key, summing
//! equal monomials. Also on one thread this beats the heap at these sizes
//! (measured 2026-12-17, `parallel_expand` in `crates/verin/examples`). The
//! partial products cost memory: up to one copy of the product per chunk's
//! share of its monomials, against one heap entry per row.

mod accumulate;
mod bands;
mod dense;

use std::collections::BinaryHeap;

use verin_arithmetic::Integer;
use verin_execution::{Run, map_in_order};

use super::Monomial;
use super::packed::Packing;
use crate::PolynomialError;

/// Products up to this many are sorted; more are merged by the heap.
const SORTED_PRODUCTS: usize = 1 << 16;

/// Keys of factors with up to this many terms together live on the stack.
const STACK_KEYS: usize = 64;

/// Term products between two cancellation checks.
const PRODUCTS_PER_CHECK: usize = 4096;

/// From this many term products, the product is taken in chunks of rows
/// (in parallel when the run has threads). About 5 to 10 million instructions, ten times
/// what starting a few helper threads costs (docs/design/parallelism.md,
/// "Grain and threshold").
pub const PARALLEL_MINIMUM_PRODUCTS: usize = 1 << 18;

/// Terms by packed key, in decreasing order of key.
type Keyed = Vec<(u64, Integer)>;

/// The terms of `left * right`, both nonzero and sorted in decreasing
/// lexicographic order, with `packing` holding every product's exponents.
pub(crate) fn multiply_packed(
    left: &[(Monomial, Integer)],
    right: &[(Monomial, Integer)],
    packing: &Packing,
    run: &Run,
) -> Result<Vec<(Monomial, Integer)>, PolynomialError> {
    // Small products keep their keys on the stack.
    let mut stack = [0u64; STACK_KEYS];
    let mut heap = Vec::new();
    let all_keys: &mut [u64] = if left.len() + right.len() <= STACK_KEYS {
        &mut stack[..left.len() + right.len()]
    } else {
        heap.resize(left.len() + right.len(), 0);
        &mut heap
    };
    let (left_keys, right_keys) = all_keys.split_at_mut(left.len());
    fill_keys(left_keys, left, packing);
    fill_keys(right_keys, right, packing);
    let (left_keys, right_keys) = (&*left_keys, &*right_keys);
    if let Some(terms) = accumulate::multiply(left, right, left_keys, right_keys, packing, run)? {
        return Ok(terms);
    }
    if let Some(terms) = bands::multiply(left, right, left_keys, right_keys, packing, run)? {
        return Ok(terms);
    }
    let products = left.len().saturating_mul(right.len());
    let unpack = |key| packing.unpack(key);
    if products >= PARALLEL_MINIMUM_PRODUCTS && left.len() > 1 {
        let keyed = chunked_products(left, right, left_keys, right_keys, run)?;
        let mut terms = Vec::with_capacity(keyed.len());
        for (key, coefficient) in keyed {
            terms.push((unpack(key), coefficient));
        }
        return Ok(terms);
    }
    products_of(left, right, left_keys, right_keys, &unpack, run)
}

/// The product of the two factors, by sorting or by the heap, each term's
/// key turned into `T` by `unpack` (a monomial, or the key itself).
fn products_of<T>(
    left: &[(Monomial, Integer)],
    right: &[(Monomial, Integer)],
    left_keys: &[u64],
    right_keys: &[u64],
    unpack: &impl Fn(u64) -> T,
    run: &Run,
) -> Result<Vec<(T, Integer)>, PolynomialError> {
    if left.len().saturating_mul(right.len()) <= SORTED_PRODUCTS {
        sorted_products(left, right, left_keys, right_keys, unpack, run)
    } else {
        merged_products(left, right, left_keys, right_keys, unpack, run)
    }
}

/// The product from chunks of the left factor's rows, multiplied in
/// parallel and merged by key.
fn chunked_products(
    left: &[(Monomial, Integer)],
    right: &[(Monomial, Integer)],
    left_keys: &[u64],
    right_keys: &[u64],
    run: &Run,
) -> Result<Keyed, PolynomialError> {
    let rows = (SORTED_PRODUCTS / right.len()).max(1);
    let mut chunks = Vec::with_capacity(left.len().div_ceil(rows));
    let mut start = 0;
    while start < left.len() {
        let end = (start + rows).min(left.len());
        chunks.push((start, end));
        start = end;
    }
    let partials = map_in_order(run, &chunks, |_, &(start, end)| {
        products_of(
            &left[start..end],
            right,
            &left_keys[start..end],
            right_keys,
            &|key| key,
            run,
        )
    })?;
    merge(partials, run)
}

/// The sum of partial products, each in decreasing order of key: a merge
/// by Johnson's heap over the partials, equal keys summed in chunk order.
fn merge(partials: Vec<Keyed>, run: &Run) -> Result<Keyed, PolynomialError> {
    let mut iterators: Vec<_> = partials.into_iter().map(Vec::into_iter).collect();
    let mut heap = BinaryHeap::with_capacity(iterators.len());
    let mut heads: Vec<Option<Integer>> = Vec::with_capacity(iterators.len());
    for (chunk, iterator) in iterators.iter_mut().enumerate() {
        match iterator.next() {
            Some((key, coefficient)) => {
                heap.push((key, std::cmp::Reverse(chunk)));
                heads.push(Some(coefficient));
            }
            None => heads.push(None),
        }
    }
    let mut terms: Keyed = Vec::new();
    let mut current: Option<(u64, Integer)> = None;
    let mut count = 0usize;
    while let Some((key, std::cmp::Reverse(chunk))) = heap.pop() {
        count += 1;
        if count.is_multiple_of(PRODUCTS_PER_CHECK) {
            run.check()?;
        }
        let coefficient = heads[chunk].take().expect("a chunk in the heap has a head");
        current = Some(match current {
            Some((existing, sum)) if existing == key => (key, sum.add(&coefficient)),
            Some((existing, sum)) => {
                if !sum.is_zero() {
                    terms.push((existing, sum));
                }
                (key, coefficient)
            }
            None => (key, coefficient),
        });
        if let Some((next, coefficient)) = iterators[chunk].next() {
            heap.push((next, std::cmp::Reverse(chunk)));
            heads[chunk] = Some(coefficient);
        }
    }
    if let Some((key, sum)) = current
        && !sum.is_zero()
    {
        terms.push((key, sum));
    }
    Ok(terms)
}

/// The product by sorting every term product's key.
fn sorted_products<T>(
    left: &[(Monomial, Integer)],
    right: &[(Monomial, Integer)],
    left_keys: &[u64],
    right_keys: &[u64],
    unpack: &impl Fn(u64) -> T,
    run: &Run,
) -> Result<Vec<(T, Integer)>, PolynomialError> {
    let mut terms = Vec::with_capacity(left.len() * right.len());
    // Entries `(key, i, j)` for the product of `left[i]` and `right[j]`:
    // row `i + 1` enters when row `i` leaves column 0, so the heap holds at
    // most one entry per row.
    let mut products = Vec::with_capacity(left.len() * right.len());
    let mut i = 0;
    while i < left.len() {
        let mut j = 0;
        while j < right.len() {
            products.push((left_keys[i] + right_keys[j], i as u32, j as u32));
            j += 1;
        }
        i += 1;
    }
    products.sort_unstable_by_key(|product| std::cmp::Reverse(product.0));
    let mut current = products[0].0;
    let mut sum = Sum::default();
    let mut count = 0;
    for (key, i, j) in products {
        if key != current {
            push_term(&mut terms, current, std::mem::take(&mut sum), unpack);
            current = key;
        }
        count += 1;
        sum.add_product(&left[i as usize].1, &right[j as usize].1, count, run)?;
    }
    push_term(&mut terms, current, sum, unpack);
    Ok(terms)
}

/// The product by Johnson's heap.
fn merged_products<T>(
    left: &[(Monomial, Integer)],
    right: &[(Monomial, Integer)],
    left_keys: &[u64],
    right_keys: &[u64],
    unpack: &impl Fn(u64) -> T,
    run: &Run,
) -> Result<Vec<(T, Integer)>, PolynomialError> {
    let mut terms = Vec::with_capacity(left.len() + right.len());
    // Entries `(key, i, j)` for the product of `left[i]` and `right[j]`:
    // row `i + 1` enters when row `i` leaves column 0, so the heap holds at
    // most one entry per row, and every entry pushed is at most the one
    // popped, so keys leave in decreasing order.
    let mut heap = BinaryHeap::with_capacity(left.len());
    heap.push((left_keys[0] + right_keys[0], 0u32, 0u32));
    let mut current = left_keys[0] + right_keys[0];
    let mut sum = Sum::default();
    let mut count = 0;
    while let Some((key, i, j)) = heap.pop() {
        if key != current {
            push_term(&mut terms, current, std::mem::take(&mut sum), unpack);
            current = key;
        }
        count += 1;
        let (i, j) = (i as usize, j as usize);
        sum.add_product(&left[i].1, &right[j].1, count, run)?;
        if j == 0 && i + 1 < left.len() {
            heap.push((left_keys[i + 1] + right_keys[0], (i + 1) as u32, 0));
        }
        if j + 1 < right.len() {
            heap.push((left_keys[i] + right_keys[j + 1], i as u32, (j + 1) as u32));
        }
    }
    push_term(&mut terms, current, sum, unpack);
    Ok(terms)
}

/// Appends the term `sum * key` unless the sum is zero.
fn push_term<T>(terms: &mut Vec<(T, Integer)>, key: u64, sum: Sum, unpack: &impl Fn(u64) -> T) {
    let coefficient = sum.finish();
    if !coefficient.is_zero() {
        terms.push((unpack(key), coefficient));
    }
}

fn fill_keys(keys: &mut [u64], terms: &[(Monomial, Integer)], packing: &Packing) {
    let mut index = 0;
    while index < terms.len() {
        keys[index] = packing.pack(&terms[index].0);
        index += 1;
    }
}

/// A sum of coefficient products: in `i128` while it fits, the rest as an
/// [`Integer`].
#[derive(Default)]
struct Sum {
    small: i128,
    large: Option<Integer>,
}

impl Sum {
    fn add_product(
        &mut self,
        left: &Integer,
        right: &Integer,
        count: usize,
        run: &Run,
    ) -> Result<(), PolynomialError> {
        if count.is_multiple_of(PRODUCTS_PER_CHECK) {
            run.check()?;
        }
        if let (Some(a), Some(b)) = (left.to_i64(), right.to_i64()) {
            // Two `i64` values multiply within `i128`.
            if let Some(sum) = self.small.checked_add(i128::from(a) * i128::from(b)) {
                self.small = sum;
                return Ok(());
            }
        }
        let product = left.multiply(right, run)?;
        self.large = Some(match &self.large {
            Some(large) => large.add(&product),
            None => product,
        });
        Ok(())
    }

    fn finish(self) -> Integer {
        let small = Integer::from_i128(self.small);
        match self.large {
            Some(large) => large.add(&small),
            None => small,
        }
    }
}
