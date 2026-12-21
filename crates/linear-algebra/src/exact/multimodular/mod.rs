//! Multi-modular determinant, linear solve and rank over the integers.
//! Determinants and Cramer numerators are reconstructed by the Chinese
//! remainder theorem once the prime product exceeds twice their bound.
//!
//! Each prime's elimination is independent of the others, so the primes run
//! in parallel (`map_in_order`, up to `run.threads()` workers). The primes
//! and their number depend only on the matrix, never on the thread count,
//! and the residues are combined in prime order, so the work and the result
//! are the same on any number of threads (see docs/design/parallelism.md).
//!
//! Unlike Bareiss elimination, whose entries grow to the size of the
//! determinant, every elimination step here is machine-word arithmetic.

use verin_execution::{Interrupt, Run, map_in_order};
use verin_kernel::{Error, Integer};
use verin_number_theory::{Modulus, is_prime_u64, remainder_u64};

mod blocked;
pub(crate) mod crt;
mod divisor;
pub(crate) mod garner;
pub(crate) mod gaussian;
mod lift_solve;
mod narrow_solve;
pub(crate) mod pencil;
mod rank;
mod solve;
pub(crate) mod word;

pub use rank::rank;
pub(super) use solve::inverse;
pub use solve::solve;

use garner::Garner;

/// The largest prime below `2^63`, so sums of two residues never overflow.
pub(super) const LARGEST_PRIME: u64 = 9_223_372_036_854_775_783;

/// Every prime used is above `2^62`, so `k` primes multiply to more than
/// `2^(62 k)`.
const PRIME_BITS: u64 = 62;

/// Below this estimated number of row updates, primes run on the calling
/// thread to avoid overhead. This cutoff was measured with the shared
/// general modular arithmetic (see docs/design/parallelism.md); determinant
/// uses cheaper reciprocal updates but retains the conservative cutoff.
/// The determinant estimate is `primes · size³ / 3`.
pub const PARALLEL_MINIMUM_MULTIPLICATIONS: u64 = 1 << 15;

/// An upper bound on the number of determinant primes: their product
/// exceeds twice Hadamard's bound `∏ ‖row‖₂`. Finding a divisor of the
/// determinant can lower the actual number needed.
pub fn primes_needed(size: usize, entries: &[Integer], run: &Run) -> Result<usize, Error> {
    Ok(determinant_bound_bits(size, entries, run)?
        .div_ceil(determinant_prime_bits(size, entries))
        .max(1) as usize)
}

fn determinant_prime_bits(size: usize, entries: &[Integer]) -> u64 {
    // A panel update saves modular reductions on large dense matrices.
    // The cheaper single-column path is still useful for sparse or small ones.
    if size >= 72
        && entries
            .iter()
            .filter(|entry| !entry.is_zero())
            .take(entries.len() * 3 / 4)
            .count()
            == entries.len() * 3 / 4
    {
        blocked::PRIME_BITS
    } else {
        PRIME_BITS
    }
}

fn determinant_bound_bits(size: usize, entries: &[Integer], run: &Run) -> Result<u64, Error> {
    let mut bits: u64 = 0;
    for row in 0..size {
        bits += bound_bits(&entries[row * size..(row + 1) * size], run)?;
    }
    // Product > 2 · bound needs one more bit than the Hadamard exponent.
    Ok(bits + 1)
}

/// `b` with `‖row‖₂ < 2^b`: half the bit length of the sum of squares,
/// rounded up.
fn bound_bits(row: &[Integer], run: &Run) -> Result<u64, Error> {
    bound_bits_with(row, Integer::ZERO, run)
}

pub(super) fn bound_bits_with(
    row: &[Integer],
    mut squares: Integer,
    run: &Run,
) -> Result<u64, Error> {
    for entry in row {
        squares = squares.add(&entry.multiply(entry, run)?);
    }
    Ok(squares.bit_length().div_ceil(2))
}

/// The `count` largest primes below `2^63`, largest first.
pub fn primes(count: usize) -> Vec<u64> {
    prime_candidates()
        .filter(|&candidate| is_prime_u64(candidate))
        .take(count)
        .collect()
}

fn prime_candidates() -> impl Iterator<Item = u64> {
    ((1 << PRIME_BITS)..=LARGEST_PRIME).rev().step_by(2)
}

/// Select primes in decreasing order, allowing a caller to omit bad primes.
pub(super) fn select_primes(
    count: usize,
    keep: impl Fn(u64) -> bool,
    run: &Run,
) -> Result<Vec<u64>, Interrupt> {
    let mut primes = Vec::with_capacity(count);
    for candidate in prime_candidates() {
        if primes.len() == count {
            break;
        }
        run.check()?;
        if is_prime_u64(candidate) && keep(candidate) {
            primes.push(candidate);
        }
    }
    assert_eq!(primes.len(), count, "enough primes above 2^62");
    Ok(primes)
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
    let prime_bits = determinant_prime_bits(size, entries);
    let use_panels = prime_bits == blocked::PRIME_BITS;
    let mut bits = determinant_bound_bits(size, entries, run)?;
    let divisor = if use_panels {
        divisor::determinant_divisor(size, entries, bits - 1, run)?.unwrap_or(Integer::ONE)
    } else {
        Integer::ONE
    };
    // d >= 2^(bit_length(d) - 1), so |det/d| needs this many fewer bits.
    bits -= divisor.bit_length() - 1;
    let usable = |p| divisor == Integer::ONE || remainder_u64(&divisor, p) != 0;
    let primes = if use_panels {
        let count = bits.div_ceil(blocked::PRIME_BITS).max(1) as usize;
        let mut primes = Vec::with_capacity(count);
        for p in ((1 << blocked::PRIME_BITS)..=blocked::PRIME_MAXIMUM)
            .rev()
            .step_by(2)
        {
            run.check()?;
            if is_prime_u64(p) && usable(p) {
                primes.push(p);
                if primes.len() == count {
                    break;
                }
            }
        }
        assert_eq!(
            primes.len(),
            count,
            "enough primes for the determinant bound"
        );
        primes
    } else {
        select_primes(bits.div_ceil(PRIME_BITS).max(1) as usize, usable, run)?
    };
    let task = |_: usize, prime: &u64| {
        if use_panels {
            blocked::determinant(size, entries, *prime, run)
        } else {
            determinant_modulo(size, entries, *prime, run)
        }
    };
    let work = (primes.len() as u64).saturating_mul((size as u64).pow(3) / 3);
    let residues = if run.threads() == 1 || work < minimum_multiplications {
        sequentially(&primes, task)?
    } else {
        map_in_order(run, &primes, task)?
    };
    let garner = Garner::new(&primes, run)?;
    if divisor == Integer::ONE {
        return Ok(garner.reconstruct(|index| residues[index], run)?);
    }
    let quotient_residues: Vec<_> = primes
        .iter()
        .zip(residues)
        .map(|(&p, r)| {
            let modulus = Modulus::new(p).expect("prime modulus");
            let inverse = modulus
                .inverse(remainder_u64(&divisor, p))
                .expect("avoided primes dividing the divisor");
            modulus.multiply(r, inverse)
        })
        .collect();
    Ok(garner
        .reconstruct(|index| quotient_residues[index], run)?
        .multiply(&divisor, run)?)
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
    // Horner reduction in base 2^64. Reuse the reciprocal of the base
    // over every magnitude limb and keep the sign out of the big integer.
    let radix = Multiplier::new(((1u128 << 64) % u128::from(prime)) as u64, prime);
    let mut matrix: Vec<_> = entries
        .iter()
        .map(|value| {
            if let Some(small) = value.to_i64() {
                let residue = small.unsigned_abs() % prime;
                return if small < 0 {
                    modulus.negate(residue)
                } else {
                    residue
                };
            }
            let mut residue = 0;
            for &limb in value.magnitude_limbs().iter().rev() {
                residue = modulus.add(radix.apply(residue, prime), limb % prime);
            }
            if value.is_negative() {
                modulus.negate(residue)
            } else {
                residue
            }
        })
        .collect();
    let mut determinant = 1;
    for column in 0..size {
        run.check()?;
        let trailing = &mut matrix[column * size..];
        let Some(offset) = trailing.chunks_exact(size).position(|row| row[column] != 0) else {
            return Ok(0);
        };
        if offset != 0 {
            let (above, below) = trailing.split_at_mut(offset * size);
            above[column..size].swap_with_slice(&mut below[column..size]);
            determinant = modulus.negate(determinant);
        }
        let (source, below) = trailing.split_at_mut(size);
        let pivot = source[column];
        determinant = modulus.multiply(determinant, pivot);
        if below.is_empty() {
            break;
        }
        let inverse = modulus
            .inverse(pivot)
            .expect("nonzero residue modulo a prime");
        let inverse = Multiplier::new(inverse, prime);
        for row in below.chunks_exact_mut(size) {
            let entry = row[column];
            if entry != 0 {
                let factor = inverse.apply(entry, prime);
                subtract_scaled(&mut row[column + 1..], &source[column + 1..], factor, prime);
            }
        }
    }
    Ok(determinant)
}

/// A fixed multiplier modulo a prime below 2^63. Precompute the scaled
/// reciprocal so a whole row needs no double-width divisions.
#[derive(Clone, Copy)]
pub(super) struct Multiplier {
    factor: u64,
    reciprocal: u64,
}

impl Multiplier {
    pub(super) fn new(factor: u64, prime: u64) -> Self {
        let reciprocal = ((u128::from(factor) << 64) / u128::from(prime)) as u64;
        Self { factor, reciprocal }
    }

    #[inline]
    pub(super) fn apply(self, value: u64, prime: u64) -> u64 {
        // Shoup multiplication: q underestimates floor(value * factor / p)
        // by at most one. The difference is < 2p < 2^64, so its low word
        // is the whole difference even though both products can overflow.
        let q = ((u128::from(value) * u128::from(self.reciprocal)) >> 64) as u64;
        let residue = value
            .wrapping_mul(self.factor)
            .wrapping_sub(q.wrapping_mul(prime));
        if residue >= prime {
            residue - prime
        } else {
            residue
        }
    }
}

/// `row ← row − factor · source` for a fixed factor and prime < 2^63.
pub(super) fn subtract_scaled(row: &mut [u64], source: &[u64], factor: u64, prime: u64) {
    let multiplier = Multiplier::new(factor, prime);
    subtract_multiple(row, source, multiplier, prime);
}

fn subtract_multiple(row: &mut [u64], source: &[u64], multiplier: Multiplier, prime: u64) {
    for (cell, &value) in row.iter_mut().zip(source) {
        let term = multiplier.apply(value, prime);
        let (difference, borrow) = cell.overflowing_sub(term);
        *cell = if borrow {
            difference.wrapping_add(prime)
        } else {
            difference
        };
    }
}
