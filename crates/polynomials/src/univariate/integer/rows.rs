//! Row operations of the core loops, each a single loop: Aeneas does not
//! yet translate an early return (such as `?`) from an inner loop, so inner
//! loops live in these helpers.

use cedar_arithmetic::Integer;
use cedar_execution::{Interrupt, Run};

/// `target[offset + j] += factor * row[j]` for every `j`.
pub(crate) fn add_scaled_row(
    target: &mut [Integer],
    offset: usize,
    factor: &Integer,
    row: &[Integer],
    run: &Run,
) -> Result<(), Interrupt> {
    let mut j = 0;
    while j < row.len() {
        let product = factor.multiply(&row[j], run)?;
        target[offset + j] = target[offset + j].add(&product);
        j += 1;
    }
    Ok(())
}

/// `target[offset + j] -= factor * row[j]` for `j < count`.
pub(crate) fn subtract_scaled_row(
    target: &mut [Integer],
    offset: usize,
    factor: &Integer,
    row: &[Integer],
    count: usize,
    run: &Run,
) -> Result<(), Interrupt> {
    let mut j = 0;
    while j < count {
        let product = factor.multiply(&row[j], run)?;
        target[offset + j] = target[offset + j].subtract(&product);
        j += 1;
    }
    Ok(())
}

/// `target[k] *= factor` for `k < count`.
pub(crate) fn scale_prefix(
    target: &mut [Integer],
    count: usize,
    factor: &Integer,
    run: &Run,
) -> Result<(), Interrupt> {
    let mut k = 0;
    while k < count {
        target[k] = target[k].multiply(factor, run)?;
        k += 1;
    }
    Ok(())
}
