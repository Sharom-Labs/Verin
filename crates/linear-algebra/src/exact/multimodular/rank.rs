//! The rank over the rationals from ranks modulo primes. The rank modulo a
//! prime never exceeds the rational rank `r`, and equals it unless the
//! prime divides every nonzero `r × r` minor. When the largest image
//! rank is `k`, only minors of size `k + 1` need to vanish. Their absolute
//! values are bounded by the product of the `k + 1` largest row norms.
//! If the product of the tested primes exceeds that bound, no nonzero
//! such minor could be divisible by all of them. A full rank decides at once.

use verin_execution::{Interrupt, Run, map_in_order};
use verin_kernel::{Error, Integer};
use verin_number_theory::Modulus;

use super::{LARGEST_PRIME, PRIME_BITS, bound_bits, select_primes};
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
    let first = task(0, &LARGEST_PRIME)?;
    if first == full {
        return Ok(first);
    }
    let mut bounds = Vec::with_capacity(rows);
    for row in entries.chunks_exact(columns) {
        let bits = bound_bits(row, run)?;
        if bits != 0 {
            bounds.push(bits);
        }
    }
    bounds.sort_unstable_by(|a, b| b.cmp(a));
    let prefix: Vec<u64> = std::iter::once(0)
        .chain(bounds.iter().scan(0, |sum, bits| {
            *sum += bits;
            Some(*sum)
        }))
        .collect();
    let upper = full.min(bounds.len());
    // Select from a common pool so all tested moduli are distinct when the
    // rank grows. The upper bound uses minors of order at most `upper`.
    if first == upper {
        return Ok(first);
    }
    let max_count = prefix[upper].div_ceil(PRIME_BITS).max(1) as usize;
    let rest = select_primes(max_count - 1, |prime| prime != LARGEST_PRIME, run)?;
    let mut tested = 1;
    let mut best = first;
    while best < upper {
        let count = prefix[best + 1].div_ceil(PRIME_BITS) as usize;
        if tested >= count {
            break;
        }
        let more = &rest[tested - 1..count - 1];
        let work = (more.len() as u64)
            .saturating_mul((rows * columns) as u64)
            .saturating_mul(full as u64);
        if run.threads() == 1 || work < PARALLEL_MINIMUM_UPDATES {
            for (index, prime) in more.iter().enumerate() {
                best = best.max(task(index, prime)?);
                if best == upper {
                    return Ok(best);
                }
            }
        } else {
            for rank in map_in_order(run, more, task)? {
                best = best.max(rank);
            }
        }
        tested = count;
    }
    Ok(best)
}
