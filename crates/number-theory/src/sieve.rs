//! The sieve of Eratosthenes.

use cedar_execution::{Interrupt, Run};

/// Sieve entries between two cancellation checks.
const ENTRIES_PER_CHECK: usize = 1 << 16;

/// The primes `p ≤ limit` in increasing order. Sieves odd numbers only, so
/// memory is `limit / 2` bytes; checks `run` as it goes.
pub fn primes_up_to(limit: u64, run: &Run) -> Result<Vec<u64>, Interrupt> {
    let mut primes = Vec::new();
    if limit < 2 {
        return Ok(primes);
    }
    run.check()?;
    primes.push(2);
    // Entry i stands for 2i + 1.
    let size = (limit as usize - 1) / 2 + 1;
    let mut composite = vec![false; size];
    let mut index = 1;
    let mut since_check = 0;
    while index < size {
        if !composite[index] {
            let prime = 2 * index + 1;
            primes.push(prime as u64);
            if prime <= (limit as usize) / prime {
                let mut multiple = prime * prime / 2;
                while multiple < size {
                    composite[multiple] = true;
                    multiple += prime;
                    since_check += 1;
                }
            }
        }
        index += 1;
        since_check += 1;
        if since_check >= ENTRIES_PER_CHECK {
            run.check()?;
            since_check = 0;
        }
    }
    Ok(primes)
}
