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

/// The transform, in place, of residues below `4p`, of the node `first` of
/// its level in the tree (zero for the cyclic transform). The length is a
/// power of two; results are below `4p`.
fn forward(
    values: &mut [u64],
    first: usize,
    field: &Field,
    roots: &Roots,
    run: &Run,
) -> Result<(), Interrupt> {
    let double = 2 * field.prime;
    let mut first = first;
    let mut half = values.len() / 2;
    while half > 0 {
        run.check()?;
        for (block, &root) in values.chunks_exact_mut(2 * half).zip(&roots.0[first..]) {
            let (left, right) = block.split_at_mut(half);
            for (x, y) in left.iter_mut().zip(right) {
                let a = (*x).min((*x).wrapping_sub(double));
                let b = field.scale_lazy(root, *y);
                *x = a + b;
                *y = a + double - b;
            }
        }
        first *= 2;
        half /= 2;
    }
    Ok(())
}

/// The inverse of [`forward`] times the length, for values below `2p`.
fn inverse(
    values: &mut [u64],
    first: usize,
    field: &Field,
    roots: &Roots,
    run: &Run,
) -> Result<(), Interrupt> {
    let double = 2 * field.prime;
    let mut half = 1;
    while half < values.len() {
        run.check()?;
        // The children of a node are twice and twice plus one its index.
        let offset = first * (values.len() / (2 * half));
        for (index, block) in values.chunks_exact_mut(2 * half).enumerate() {
            let index = offset + index;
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

/// Whether [`product`] works modulo a polynomial of degree three quarters
/// of the next power of two.
pub(super) fn saves_a_quarter(length: usize) -> bool {
    let size = length.next_power_of_two();
    size >= 16 && length <= size / 4 * 3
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
    let roots = Roots::new(field, size.trailing_zeros());
    let mut values = if saves_a_quarter(length) {
        three_quarters(&left, right.as_deref(), size / 2, field, &roots, run)?
    } else {
        cyclic(left, right, size, 0, field, &roots, run)?
    };
    values.truncate(length);
    Ok(values)
}

/// The reduced product in the node `first` of the level whose nodes have
/// degree `size`.
fn cyclic(
    left: Vec<u64>,
    right: Option<Vec<u64>>,
    size: usize,
    first: usize,
    field: &Field,
    roots: &Roots,
    run: &Run,
) -> Result<Vec<u64>, Interrupt> {
    let mut values = left;
    values.resize(size, 0);
    forward(&mut values, first, field, roots, run)?;
    if let Some(mut other) = right {
        other.resize(size, 0);
        forward(&mut other, first, field, roots, run)?;
        for (x, &y) in values.iter_mut().zip(&other) {
            *x = field.product_over_radix(field.normalize(*x), y);
        }
    } else {
        for x in &mut values {
            let reduced = field.normalize(*x);
            *x = field.product_over_radix(reduced, reduced);
        }
    }
    inverse(&mut values, first, field, roots, run)?;
    let norm = field.transform_norm(size.trailing_zeros());
    for x in &mut values {
        *x = field.scale(norm, *x);
    }
    Ok(values)
}

/// The product modulo `(x^n - 1)(x^(n/2) - i)` with `i^2 = -1`, which has
/// degree `3 n / 2`: enough for a product of that length, at three
/// quarters of the work modulo `x^(2n) - 1`. This is one step of the
/// truncated transform of van der Hoeven ("The truncated Fourier transform
/// and applications", 2004).
fn three_quarters(
    left: &[u64],
    right: Option<&[u64]>,
    n: usize,
    field: &Field,
    roots: &Roots,
    run: &Run,
) -> Result<Vec<u64>, Interrupt> {
    // `w(1)` is the square root of -1 at node two of the level of degree
    // n / 2, whose modulus is x^(n/2) - w(1).
    let root = roots.0[1];
    let wrapped = |values: &[u64]| {
        let (low, high) = values.split_at(values.len().min(n));
        let mut result = low.to_vec();
        for (x, &y) in result.iter_mut().zip(high) {
            *x += y;
        }
        result
    };
    let reduced = |values: &[u64]| {
        let mut result = vec![0; n / 2];
        let mut parts = values.chunks(n / 2);
        if let Some(part) = parts.next() {
            result[..part.len()].copy_from_slice(part);
        }
        if let Some(part) = parts.next() {
            for (x, &y) in result.iter_mut().zip(part) {
                *x += field.scale(root, y);
            }
        }
        if let Some(part) = parts.next() {
            for (x, &y) in result.iter_mut().zip(part) {
                *x += field.prime - y;
            }
        }
        result
    };
    let mut values = cyclic(wrapped(left), right.map(wrapped), n, 0, field, roots, run)?;
    let second = cyclic(
        reduced(left),
        right.map(reduced),
        n / 2,
        2,
        field,
        roots,
        run,
    )?;
    // With A the first image, the product is A + (x^n - 1) B, and modulo
    // the second factor x^n - 1 is -2, so B is half of A minus the second
    // image there.
    let half = field.factor(field.prime.div_ceil(2));
    values.resize(n + n / 2, 0);
    let (low, rest) = values.split_at_mut(n / 2);
    let (middle, high) = rest.split_at_mut(n / 2);
    for (((x, &y), out), &image) in low.iter_mut().zip(&*middle).zip(high).zip(&second) {
        let sum = *x + field.scale_lazy(root, y) + field.prime - image;
        let quotient = field.scale(half, sum);
        *out = quotient;
        let difference = *x + field.prime - quotient;
        *x = difference.min(difference.wrapping_sub(field.prime));
    }
    Ok(values)
}
