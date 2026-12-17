//! Deterministic Miller–Rabin for `u64`.

use super::SMALL_PRIMES;
use crate::modular::Montgomery;

/// Whether `n` is prime, exactly.
///
/// Trial division by the primes below 100, then strong probable-prime tests
/// to the first `k` prime bases, where `k` is the smallest count whose least
/// strong pseudoprime ψ_k (OEIS A014233; Jaeschke 1993, Sorenson and Webster
/// 2015) exceeds `n`. The first 12 primes suffice for every `u64`, since
/// ψ_12 = 318665857834031151167461 > 2^64.
pub fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    let mut index = 0;
    while index < SMALL_PRIMES.len() {
        let prime = SMALL_PRIMES[index];
        if n == prime {
            return true;
        }
        if n.is_multiple_of(prime) {
            return false;
        }
        index += 1;
    }
    // Every n below 101^2 without a factor below 100 is prime.
    if n < 10_201 {
        return true;
    }
    let base_count = witness_count(n);
    let montgomery = Montgomery::new(n);
    let mut exponent = n - 1;
    let mut twos = 0;
    while exponent.is_multiple_of(2) {
        exponent /= 2;
        twos += 1;
    }
    let mut base_index = 0;
    while base_index < base_count {
        if !strong_probable_prime(&montgomery, n, SMALL_PRIMES[base_index], exponent, twos) {
            return false;
        }
        base_index += 1;
    }
    true
}

/// How many leading prime bases make Miller–Rabin exact below `n`.
fn witness_count(n: u64) -> usize {
    if n < 2_047 {
        1
    } else if n < 1_373_653 {
        2
    } else if n < 25_326_001 {
        3
    } else if n < 3_215_031_751 {
        4
    } else if n < 2_152_302_898_747 {
        5
    } else if n < 3_474_749_660_383 {
        6
    } else if n < 341_550_071_728_321 {
        7
    } else if n < 3_825_123_056_546_413_051 {
        9
    } else {
        12
    }
}

/// The strong probable-prime test to `base` for odd `n = exponent * 2^twos + 1`.
pub(crate) fn strong_probable_prime(
    montgomery: &Montgomery,
    n: u64,
    base: u64,
    exponent: u64,
    twos: u32,
) -> bool {
    let base = base % n;
    if base == 0 {
        return true;
    }
    let one = montgomery.one();
    let minus_one = montgomery.subtract(0, one);
    let mut value = montgomery.power_form(montgomery.encode(base), exponent);
    if value == one || value == minus_one {
        return true;
    }
    let mut step = 1;
    while step < twos {
        value = montgomery.multiply(value, value);
        if value == minus_one {
            return true;
        }
        if value == one {
            return false;
        }
        step += 1;
    }
    false
}
