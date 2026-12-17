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
//! until a product or a sum leaves it.

use std::collections::BinaryHeap;

use cedar_arithmetic::Integer;
use cedar_execution::Run;

use super::Monomial;
use super::packed::Packing;
use crate::PolynomialError;

/// Products up to this many are sorted; more are merged by the heap.
const SORTED_PRODUCTS: usize = 1 << 16;

/// Keys of factors with up to this many terms together live on the stack.
const STACK_KEYS: usize = 64;

/// Term products between two cancellation checks.
const PRODUCTS_PER_CHECK: usize = 4096;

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
    if left.len().saturating_mul(right.len()) <= SORTED_PRODUCTS {
        sorted_products(left, right, left_keys, right_keys, packing, run)
    } else {
        merged_products(left, right, left_keys, right_keys, packing, run)
    }
}

/// The product by sorting every term product's key.
fn sorted_products(
    left: &[(Monomial, Integer)],
    right: &[(Monomial, Integer)],
    left_keys: &[u64],
    right_keys: &[u64],
    packing: &Packing,
    run: &Run,
) -> Result<Vec<(Monomial, Integer)>, PolynomialError> {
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
            push_term(&mut terms, current, std::mem::take(&mut sum), packing);
            current = key;
        }
        count += 1;
        sum.add_product(&left[i as usize].1, &right[j as usize].1, count, run)?;
    }
    push_term(&mut terms, current, sum, packing);
    Ok(terms)
}

/// The product by Johnson's heap.
fn merged_products(
    left: &[(Monomial, Integer)],
    right: &[(Monomial, Integer)],
    left_keys: &[u64],
    right_keys: &[u64],
    packing: &Packing,
    run: &Run,
) -> Result<Vec<(Monomial, Integer)>, PolynomialError> {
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
            push_term(&mut terms, current, std::mem::take(&mut sum), packing);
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
    push_term(&mut terms, current, sum, packing);
    Ok(terms)
}

/// Appends the term `sum * key` unless the sum is zero.
fn push_term(terms: &mut Vec<(Monomial, Integer)>, key: u64, sum: Sum, packing: &Packing) {
    let coefficient = sum.finish();
    if !coefficient.is_zero() {
        terms.push((packing.unpack(key), coefficient));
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
