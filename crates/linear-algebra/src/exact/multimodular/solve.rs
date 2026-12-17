//! Linear systems `A X = B` with `A` square and nonsingular over the
//! integers: `det(A)` first (multi-modular), then `det(A) · X = adj(A) · B`
//! modulo enough primes not dividing it, each prime's Gauss-Jordan
//! elimination independent (in parallel), then reconstruction. Cramer's
//! rule bounds every entry of `adj(A) · B` by the product of the rows'
//! norms of `[A | B]`, so the prime count is known in advance and no
//! rational reconstruction or check is needed.

use cedar_execution::{Interrupt, Run, map_in_order};
use cedar_kernel::{Error, Integer};
use cedar_number_theory::{Modulus, is_prime_u64, remainder_u64};

use super::garner::Garner;
use super::{FIRST_PRIME_CANDIDATE, PRIME_BITS, bound_bits, determinant};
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
    let primes = primes_not_dividing(&determinant, count, run)?;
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
    let mut numerators = Vec::with_capacity(size * width);
    for entry in 0..size * width {
        numerators.push(garner.reconstruct(|index| images[index][entry], run)?);
    }
    Ok(Some((numerators, determinant)))
}

/// The `count` largest primes below `2^63` that do not divide `value`,
/// largest first.
fn primes_not_dividing(value: &Integer, count: usize, run: &Run) -> Result<Vec<u64>, Interrupt> {
    let mut found = Vec::with_capacity(count);
    let mut candidate = FIRST_PRIME_CANDIDATE;
    while found.len() < count {
        run.check()?;
        if is_prime_u64(candidate) && remainder_u64(value, candidate) != 0 {
            found.push(candidate);
        }
        candidate -= 2;
    }
    Ok(found)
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
    let scale = remainder_u64(determinant, prime);
    let mut image = Vec::with_capacity(size * width);
    for row in 0..size {
        for column in size..columns {
            image.push(modulus.multiply(scale, matrix.entries[row * columns + column]));
        }
    }
    Ok(image)
}

/// Gauss-Jordan step: brings a pivot into row `column`, scales it to 1,
/// and clears `column` in every other row. `A` is invertible modulo the
/// prime, so a pivot exists.
fn eliminate(matrix: &mut ModularMatrix, modulus: &Modulus, column: usize) {
    let (rows, columns) = (matrix.rows, matrix.columns);
    let pivot_row = (column..rows)
        .find(|&row| matrix.entries[row * columns + column] != 0)
        .expect("the chosen prime does not divide the determinant");
    if pivot_row != column {
        for index in 0..columns {
            matrix
                .entries
                .swap(pivot_row * columns + index, column * columns + index);
        }
    }
    let inverse = modulus
        .inverse(matrix.entries[column * columns + column])
        .expect("the pivot is nonzero modulo a prime");
    for index in column..columns {
        let entry = matrix.entries[column * columns + index];
        matrix.entries[column * columns + index] = modulus.multiply(entry, inverse);
    }
    for row in 0..rows {
        let factor = matrix.entries[row * columns + column];
        if row != column && factor != 0 {
            for index in column..columns {
                let term = modulus.multiply(matrix.entries[column * columns + index], factor);
                let value = modulus.subtract(matrix.entries[row * columns + index], term);
                matrix.entries[row * columns + index] = value;
            }
        }
    }
}
