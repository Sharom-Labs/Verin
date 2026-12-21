//! The rank over the rationals from ranks modulo primes. The rank modulo a
//! prime never exceeds the rational rank `r`, and equals it unless the
//! prime divides every nonzero `r × r` minor. When the largest image
//! rank is `k`, only minors of size `k + 1` need to vanish. Their absolute
//! values are bounded by the product of the `k + 1` largest row norms.
//! If the product of the tested primes exceeds that bound, no nonzero
//! such minor could be divisible by all of them. A full rank decides at once.

use verin_execution::{Interrupt, Run, map_in_order};
use verin_kernel::{Error, Integer};
use verin_number_theory::{Modulus, is_prime_u64};

use super::{LARGEST_PRIME, PRIME_BITS, blocked, bound_bits, select_primes};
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
    let left = |bound: u64| bound.saturating_sub(PRIME_BITS);
    let count = |bound: u64, bits: u64| left(bound).div_ceil(bits) as usize;
    // Narrow primes require more images but admit a packed, delayed-
    // reduction panel kernel. Keep the old kernel for small matrices.
    let mut bits = PRIME_BITS;
    let mut rest = Vec::new();
    if full >= 96 {
        let max = count(prefix[upper], blocked::PRIME_BITS);
        for candidate in ((1 << blocked::PRIME_BITS)..=blocked::PRIME_MAXIMUM)
            .rev()
            .step_by(2)
        {
            if rest.len() == max {
                break;
            }
            run.check()?;
            if is_prime_u64(candidate) {
                rest.push(candidate);
            }
        }
        if rest.len() == max {
            bits = blocked::PRIME_BITS;
        }
    }
    if bits == PRIME_BITS {
        rest = select_primes(count(prefix[upper], bits), |p| p != LARGEST_PRIME, run)?;
    }
    let image = |i: usize, &prime: &u64| {
        if bits == blocked::PRIME_BITS {
            blocked::rank(rows, columns, entries, prime, run)
        } else {
            task(i, &prime)
        }
    };
    let mut tested = 0;
    let mut best = first;
    while best < upper {
        let needed = count(prefix[best + 1], bits);
        if tested >= needed {
            break;
        }
        let more = &rest[tested..needed];
        let work = (more.len() as u64)
            .saturating_mul((rows * columns) as u64)
            .saturating_mul(full as u64);
        if run.threads() == 1 || work < PARALLEL_MINIMUM_UPDATES {
            for (index, prime) in more.iter().enumerate() {
                best = best.max(image(index, prime)?);
                if best == upper {
                    return Ok(best);
                }
            }
        } else {
            for rank in map_in_order(run, more, image)? {
                best = best.max(rank);
            }
        }
        tested = needed;
    }
    Ok(best)
}
