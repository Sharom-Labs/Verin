//! Linear systems `A X = B` with `A` square and nonsingular over the
//! integers: `det(A)` first (multi-modular), then `det(A) · X = adj(A) · B`
//! modulo enough primes not dividing it, each prime's Gauss-Jordan
//! elimination independent (in parallel), then reconstruction. Cramer's
//! rule bounds every entry of `adj(A) · B` by the product of the rows'
//! norms of `[A | B]`, so the prime count is known in advance and no
//! rational reconstruction or check is needed.

use verin_execution::{Interrupt, Run, map_in_order};
use verin_kernel::{Error, Integer};
use verin_number_theory::{Modulus, remainder_u64};

use super::garner::Garner;
use super::{Multiplier, PRIME_BITS, bound_bits, determinant, select_primes, subtract_scaled};
use crate::exact::modular::ModularMatrix;

/// Below this estimated number of row updates (primes · size² · (size +
/// width)) the primes run on the calling thread (as for the determinant).
const PARALLEL_MINIMUM_UPDATES: u64 = 1 << 15;

/// `adj(A) · B` and `det(A)` for the `size × size` integer `A` and
/// `size × width` integer `B`, given as the rows of `[A | B]` (row-major,
/// `size + width` columns). `None` when `A` is singular.
pub fn solve(
    size: usize,
    width: usize,
    augmented: &[Integer],
    run: &Run,
) -> Result<Option<(Vec<Integer>, Integer)>, Error> {
    run.check()?;
    let columns = size + width;
    let mut matrix = Vec::with_capacity(size * size);
    for row in 0..size {
        matrix.extend_from_slice(&augmented[row * columns..row * columns + size]);
    }
    let determinant = determinant(size, &matrix, run)?;
    if determinant.is_zero() {
        return Ok(None);
    }
    let mut bits = 0;
    for row in 0..size {
        bits += bound_bits(&augmented[row * columns..(row + 1) * columns], run)?;
    }
    // Product of the primes > 2 · bound.
    let count = (bits + 1).div_ceil(PRIME_BITS).max(1) as usize;
    let primes = select_primes(count, |prime| remainder_u64(&determinant, prime) != 0, run)?;
    let task =
        |_: usize, &prime: &u64| solve_modulo(size, width, augmented, &determinant, prime, run);
    let work = (primes.len() as u64)
        .saturating_mul((size * size) as u64)
        .saturating_mul(columns as u64);
    let images: Vec<Vec<u64>> = if run.threads() == 1 || work < PARALLEL_MINIMUM_UPDATES {
        let mut images = Vec::with_capacity(primes.len());
        for (index, prime) in primes.iter().enumerate() {
            images.push(task(index, prime)?);
        }
        images
    } else {
        map_in_order(run, &primes, task)?
    };
    let garner = Garner::new(&primes, run)?;
    let reconstruct = |entry| garner.reconstruct(|index| images[index][entry], run);
    let count = size * width;
    let reconstruction_work = count.saturating_mul(primes.len().saturating_pow(2));
    let numerators = if run.threads() > 1 && reconstruction_work >= 1 << 17 {
        // Each chunk writes a contiguous part of the resulting matrix.
        let chunks: Vec<_> = (0..count).step_by(32).collect();
        map_in_order(run, &chunks, |_, &start| {
            (start..(start + 32).min(count))
                .map(reconstruct)
                .collect::<Result<Vec<_>, _>>()
        })?
        .into_iter()
        .flatten()
        .collect()
    } else {
        (0..count).map(reconstruct).collect::<Result<Vec<_>, _>>()?
    };
    Ok(Some((numerators, determinant)))
}

/// One task: `det(A) · X mod p` (row-major, `size × width`) by Gauss-Jordan
/// elimination of `[A | B]` modulo `p`, which does not divide `det(A)`.
fn solve_modulo(
    size: usize,
    width: usize,
    augmented: &[Integer],
    determinant: &Integer,
    prime: u64,
    run: &Run,
) -> Result<Vec<u64>, Interrupt> {
    run.check()?;
    let modulus = Modulus::new(prime).expect("a prime is a modulus");
    let columns = size + width;
    let mut matrix = ModularMatrix::reduce(size, columns, augmented, &modulus);
    for column in 0..size {
        run.check()?;
        eliminate(&mut matrix, &modulus, column);
    }
    let scale = Multiplier::new(remainder_u64(determinant, prime), prime);
    let mut image = Vec::with_capacity(size * width);
    for row in matrix.entries.chunks_exact(columns) {
        image.extend(row[size..].iter().map(|&value| scale.apply(value, prime)));
    }
    Ok(image)
}

/// Gauss-Jordan step: brings a pivot into row `column`, scales it to 1,
/// and clears `column` in every other row. `A` is invertible modulo the
/// prime, so a pivot exists. No subsequent step reads an earlier column.
fn eliminate(matrix: &mut ModularMatrix, modulus: &Modulus, column: usize) {
    let columns = matrix.columns;
    let (above, trailing) = matrix.entries.split_at_mut(column * columns);
    let pivot_offset = trailing
        .chunks_exact(columns)
        .position(|row| row[column] != 0)
        .expect("the chosen prime does not divide the determinant");
    if pivot_offset != 0 {
        let (before, after) = trailing.split_at_mut(pivot_offset * columns);
        before[column..columns].swap_with_slice(&mut after[column..columns]);
    }
    let (source, below) = trailing.split_at_mut(columns);
    let prime = modulus.value();
    let inverse = modulus
        .inverse(source[column])
        .expect("the pivot is nonzero modulo a prime");
    let scale = Multiplier::new(inverse, prime);
    for value in &mut source[column + 1..] {
        *value = scale.apply(*value, prime);
    }
    for row in above
        .chunks_exact_mut(columns)
        .chain(below.chunks_exact_mut(columns))
    {
        let factor = row[column];
        if factor != 0 {
            subtract_scaled(&mut row[column + 1..], &source[column + 1..], factor, prime);
        }
    }
}
