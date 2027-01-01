//! Cyclic convolution in one prime field.
//!
//! The forward transform splits `x^(2m) - c^2` into `x^m - c` and
//! `x^m + c` from the top down, so its output is in bit-reversed order; the
//! inverse runs the same tree from the bottom up, and no permutation is
//! needed. All blocks of one level share a table: block `i` uses
//! `w(i)` with `w(0) = 1`, `w(2 i)^2 = w(i)`, and `w(2 i + 1)^2 = -w(i)`,
//! which doesn't depend on the level. Values stay below `4p` forward and
//! `2p` backward (Harvey 2014).

use verin_execution::{Interrupt, Run};

use super::field::{Factor, Field};

/// The roots `w(0), w(1), ...` for transforms of length up to twice
/// their number.
pub(super) struct Roots(Vec<Factor>);

impl Roots {
    /// Roots for transforms of length `2^log`.
    pub(super) fn new(field: &Field, log: u32) -> Roots {
        let count = if log == 0 { 0 } else { 1usize << (log - 1) };
        let mut table = Vec::with_capacity(count);
        if count > 0 {
            table.push(field.factor(1));
        }
        // With `w(i) = exp(2 pi i t(i))` in the complex analogue,
        // `t(2^k + j) = t(j) + 1 / 2^(k + 2)` for `j < 2^k`.
        let mut level = 0;
        while table.len() < count {
            let step = field.factor(field.root_of_order(level + 2));
            for index in 0..table.len() {
                let value = field.scale(step, table[index].value());
                table.push(field.factor(value));
            }
            level += 1;
        }
        Roots(table)
    }
}

/// The transform, in place, of residues below `4p`. The length is a power
/// of two; results are below `4p`.
fn forward(values: &mut [u64], field: &Field, roots: &Roots, run: &Run) -> Result<(), Interrupt> {
    let double = 2 * field.prime;
    let mut half = values.len() / 2;
    while half > 0 {
        run.check()?;
        for (block, &root) in values.chunks_exact_mut(2 * half).zip(&roots.0) {
            let (left, right) = block.split_at_mut(half);
            for (x, y) in left.iter_mut().zip(right) {
                let a = (*x).min((*x).wrapping_sub(double));
                let b = field.scale_lazy(root, *y);
                *x = a + b;
                *y = a + double - b;
            }
        }
        half /= 2;
    }
    Ok(())
}

/// The inverse of [`forward`] times the length, for values below `2p`.
fn inverse(values: &mut [u64], field: &Field, roots: &Roots, run: &Run) -> Result<(), Interrupt> {
    let double = 2 * field.prime;
    let mut half = 1;
    while half < values.len() {
        run.check()?;
        for (index, block) in values.chunks_exact_mut(2 * half).enumerate() {
            let (left, right) = block.split_at_mut(half);
            if index == 0 {
                for (x, y) in left.iter_mut().zip(right) {
                    let (sum, difference) = (*x + *y, *x + double - *y);
                    *x = sum.min(sum.wrapping_sub(double));
                    *y = difference.min(difference.wrapping_sub(double));
                }
                continue;
            }
            // For `2^k <= i < 2^(k + 1)`, `1 / w(i) = -w(3 * 2^k - 1 - i)`;
            // the sign is in the order of the subtraction.
            let mirror = 3 * (1usize << index.ilog2()) - 1 - index;
            let root = roots.0[mirror];
            for (x, y) in left.iter_mut().zip(right) {
                let sum = *x + *y;
                let difference = *y + double - *x;
                *x = sum.min(sum.wrapping_sub(double));
                *y = field.scale_lazy(root, difference);
            }
        }
        half *= 2;
    }
    Ok(())
}

/// The product of two polynomials with coefficients `residues < p`, of
/// total length `left.len() + right.len() - 1`; both nonempty.
pub(super) fn product(
    left: Vec<u64>,
    right: Option<Vec<u64>>,
    length: usize,
    field: &Field,
    run: &Run,
) -> Result<Vec<u64>, Interrupt> {
    let size = length.next_power_of_two();
    let log = size.trailing_zeros();
    let roots = Roots::new(field, log);
    let mut values = left;
    values.resize(size, 0);
    forward(&mut values, field, &roots, run)?;
    if let Some(mut other) = right {
        other.resize(size, 0);
        forward(&mut other, field, &roots, run)?;
        for (x, &y) in values.iter_mut().zip(&other) {
            *x = field.product_over_radix(field.normalize(*x), y);
        }
    } else {
        for x in &mut values {
            let reduced = field.normalize(*x);
            *x = field.product_over_radix(reduced, reduced);
        }
    }
    inverse(&mut values, field, &roots, run)?;
    let norm = field.transform_norm(log);
    values.truncate(length);
    for x in &mut values {
        *x = field.scale(norm, *x);
    }
    Ok(values)
}
