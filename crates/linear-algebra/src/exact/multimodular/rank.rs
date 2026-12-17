//! The rank over the rationals from ranks modulo primes. The rank modulo a
//! prime never exceeds the rational rank `r`, and equals it unless the
//! prime divides every nonzero `r × r` minor. Every minor is bounded by the
//! product of the rows' norms (at least 1 each), so once the primes'
//! product exceeds that bound, no nonzero minor is divisible by all of
//! them, and the largest modular rank is the rank. A full modular rank
//! decides at once.

use cedar_execution::{Interrupt, Run, map_in_order};
use cedar_kernel::{Error, Integer};
use cedar_number_theory::Modulus;

use super::{PRIME_BITS, bound_bits, primes};
use crate::exact::modular::{self, ModularMatrix};

/// Below this estimated number of row updates (primes · rows · columns ·
/// the smaller of the two) the primes run on the calling thread.
const PARALLEL_MINIMUM_UPDATES: u64 = 1 << 15;

/// The rank of the `rows × columns` integer matrix `entries` (row-major).
pub fn rank(rows: usize, columns: usize, entries: &[Integer], run: &Run) -> Result<usize, Error> {
    run.check()?;
    let full = rows.min(columns);
    if full == 0 {
        return Ok(0);
    }
    let task = |_: usize, &prime: &u64| -> Result<usize, Interrupt> {
        run.check()?;
        let modulus = Modulus::new(prime).expect("a prime is a modulus");
        let matrix = ModularMatrix::reduce(rows, columns, entries, &modulus);
        modular::rank(matrix, &modulus, run)
    };
    // Try a full rank proof before computing any bounds.
    let first_prime = super::FIRST_PRIME_CANDIDATE - 24; // largest prime below 2^63
    let first = task(0, &first_prime)?;
    if first == full {
        return Ok(first);
    }
    let mut bits = 0;
    let mut nonzero_rows = 0;
    for row in entries.chunks_exact(columns) {
        // A zero row cannot belong to a nonzero minor.
        let row_bits = bound_bits(row, run)?;
        bits += row_bits;
        nonzero_rows += usize::from(row_bits != 0);
    }
    // Product of the primes > bound. The first image already counts.
    let count = bits.div_ceil(PRIME_BITS).max(1) as usize;
    if first == nonzero_rows || count == 1 {
        return Ok(first);
    }
    let primes = primes(count);
    let rest = &primes[1..];
    let work = (rest.len() as u64)
        .saturating_mul((rows * columns) as u64)
        .saturating_mul(full as u64);
    let ranks: Vec<usize> = if run.threads() == 1 || work < PARALLEL_MINIMUM_UPDATES {
        let mut ranks = Vec::with_capacity(rest.len());
        for (index, prime) in rest.iter().enumerate() {
            ranks.push(task(index, prime)?);
        }
        ranks
    } else {
        map_in_order(run, rest, task)?
    };
    Ok(ranks.into_iter().fold(first, usize::max))
}
