//! Multi-modular determinant over the integers: the determinant modulo
//! enough 63-bit primes to exceed twice Hadamard's bound, combined by the
//! Chinese remainder theorem.
//!
//! Each prime's elimination is independent of the others, so the primes run
//! in parallel (`map_in_order`, up to `run.threads()` workers). The primes
//! and their number depend only on the matrix, never on the thread count,
//! and the residues are combined in prime order, so the work and the result
//! are the same on any number of threads (see docs/design/parallelism.md).
//!
//! Unlike Bareiss elimination, whose entries grow to the size of the
//! determinant, every elimination step here is machine-word arithmetic.

use cedar_execution::{Interrupt, Run, map_in_order};
use cedar_kernel::{Error, Integer};
use cedar_number_theory::{Modulus, is_prime_u64, remainder_u64};

use super::modular::ModularMatrix;

/// The first candidate prime: `2^63 - 1`, so sums of two residues never
/// overflow.
const FIRST_PRIME_CANDIDATE: u64 = (1 << 63) - 1;

/// Every prime used is above `2^62`, so `k` primes multiply to more than
/// `2^(62 k)`.
const PRIME_BITS: u64 = 62;

/// Below this estimated number of row updates (a modular multiply and
/// subtract each, about 180 instructions with the 128-bit remainder) the
/// primes run on the calling thread. 2^15 is about 6 million instructions,
/// 1 to 2 ms: at least ten times what starting four workers costs (30 to
/// 140 µs measured), so a parallel call never pays more than a tenth in
/// overhead (see docs/design/parallelism.md, "Grain and threshold"). The
/// estimate is `primes · size³ / 3`.
pub const PARALLEL_MINIMUM_MULTIPLICATIONS: u64 = 1 << 15;

/// The number of primes the determinant of this matrix needs: their product
/// exceeds twice Hadamard's bound `∏ ‖row‖₂`, so the symmetric residue is
/// the determinant.
pub fn primes_needed(size: usize, entries: &[Integer], run: &Run) -> Result<usize, Error> {
    let mut bound_bits: u64 = 0;
    for row in 0..size {
        bound_bits += row_bound_bits(&entries[row * size..(row + 1) * size], run)?;
    }
    // Product > 2 · bound needs 62 k ≥ bound_bits + 1.
    Ok((bound_bits + 1).div_ceil(PRIME_BITS).max(1) as usize)
}

/// `b` with `‖row‖₂ < 2^b`: half the bit length of the sum of squares,
/// rounded up.
fn row_bound_bits(row: &[Integer], run: &Run) -> Result<u64, Error> {
    let mut squares = Integer::ZERO;
    for entry in row {
        squares = squares.add(&entry.multiply(entry, run)?);
    }
    Ok(squares.bit_length().div_ceil(2))
}

/// The `count` largest primes below `2^63`, largest first.
pub fn primes(count: usize) -> Vec<u64> {
    let mut found = Vec::with_capacity(count);
    let mut candidate = FIRST_PRIME_CANDIDATE;
    while found.len() < count {
        if is_prime_u64(candidate) {
            found.push(candidate);
        }
        candidate -= 2;
    }
    found
}

/// The determinant of the `size × size` integer matrix `entries`
/// (row-major), computed modulo independent primes in parallel.
pub fn determinant(size: usize, entries: &[Integer], run: &Run) -> Result<Integer, Error> {
    determinant_with_threshold(size, entries, run, PARALLEL_MINIMUM_MULTIPLICATIONS)
}

/// [`determinant`] with the primes run in parallel only from
/// `minimum_multiplications` of estimated work (0: whenever `run` has
/// several threads). For tests and measurements; the result never depends
/// on it.
pub fn determinant_with_threshold(
    size: usize,
    entries: &[Integer],
    run: &Run,
    minimum_multiplications: u64,
) -> Result<Integer, Error> {
    let primes = primes(primes_needed(size, entries, run)?);
    let task = |_: usize, prime: &u64| determinant_modulo(size, entries, *prime, run);
    let work = (primes.len() as u64).saturating_mul((size as u64).pow(3) / 3);
    let residues = if work < minimum_multiplications {
        sequentially(&primes, task)?
    } else {
        map_in_order(run, &primes, task)?
    };
    combine(&residues, &primes, run)
}

fn sequentially(
    primes: &[u64],
    task: impl Fn(usize, &u64) -> Result<u64, Interrupt>,
) -> Result<Vec<u64>, Interrupt> {
    let mut residues = Vec::with_capacity(primes.len());
    for (index, prime) in primes.iter().enumerate() {
        residues.push(task(index, prime)?);
    }
    Ok(residues)
}

/// One task: the determinant modulo one prime.
fn determinant_modulo(
    size: usize,
    entries: &[Integer],
    prime: u64,
    run: &Run,
) -> Result<u64, Interrupt> {
    run.check()?;
    let modulus = Modulus::new(prime).expect("a prime is a modulus");
    let mut matrix = ModularMatrix::reduce(size, size, entries, &modulus);
    let mut determinant = 1;
    for column in 0..size {
        run.check()?;
        determinant = eliminate_column(&mut matrix, &modulus, column, determinant);
    }
    Ok(determinant)
}

/// Pivots on `column` and clears below it; the determinant so far, times
/// the pivot (0 when there is none).
fn eliminate_column(
    matrix: &mut ModularMatrix,
    modulus: &Modulus,
    column: usize,
    determinant: u64,
) -> u64 {
    if determinant == 0 {
        return 0;
    }
    let size = matrix.rows;
    let mut pivot_row = None;
    for row in column..size {
        if pivot_row.is_none() && matrix.entries[row * size + column] != 0 {
            pivot_row = Some(row);
        }
    }
    let Some(pivot_row) = pivot_row else {
        return 0;
    };
    let mut determinant = determinant;
    if pivot_row != column {
        for index in 0..size {
            matrix
                .entries
                .swap(pivot_row * size + index, column * size + index);
        }
        determinant = modulus.negate(determinant);
    }
    let pivot = matrix.entries[column * size + column];
    determinant = modulus.multiply(determinant, pivot);
    let inverse = modulus.inverse(pivot).unwrap_or(0);
    for row in column + 1..size {
        let entry = matrix.entries[row * size + column];
        if entry != 0 {
            let factor = modulus.multiply(entry, inverse);
            subtract_row(matrix, modulus, row, column, factor);
        }
    }
    determinant
}

/// `row ← row − factor · source`, from column `source` on.
fn subtract_row(
    matrix: &mut ModularMatrix,
    modulus: &Modulus,
    row: usize,
    source: usize,
    factor: u64,
) {
    let size = matrix.columns;
    for column in source..size {
        let term = modulus.multiply(matrix.entries[source * size + column], factor);
        let value = modulus.subtract(matrix.entries[row * size + column], term);
        matrix.entries[row * size + column] = value;
    }
}

/// The integer in `(-M/2, M/2]` with the given residues, `M` the product of
/// the primes; residues are added in prime order (Garner's mixed-radix
/// form, one prime at a time).
fn combine(residues: &[u64], primes: &[u64], run: &Run) -> Result<Integer, Error> {
    let mut value = Integer::ZERO;
    let mut product = Integer::ONE;
    for (residue, prime) in residues.iter().zip(primes) {
        run.check()?;
        let modulus = Modulus::new(*prime).expect("a prime is a modulus");
        // value + product · t ≡ residue (mod prime).
        let current = remainder_u64(&value, *prime);
        let scale = remainder_u64(&product, *prime);
        let inverse = modulus.inverse(scale).expect("distinct primes are coprime");
        let step = modulus.multiply(modulus.subtract(*residue, current), inverse);
        value = value.add(&product.multiply(&Integer::from_u64(step), run)?);
        product = product.multiply(&Integer::from_u64(*prime), run)?;
    }
    // Symmetric range: subtract the product when value > product / 2.
    if value.shift_left(1) > product {
        value = value.subtract(&product);
    }
    Ok(value)
}
