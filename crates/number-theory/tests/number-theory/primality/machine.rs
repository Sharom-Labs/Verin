//! Deterministic primality for machine words, against stored values.

use verin_number_theory::is_prime_u64;

use crate::support::{Generator, MANY_CASES};

/// The ten largest primes below 2^64 (stored reference).
const PRIMES_BELOW_2_64: [u64; 10] = [
    18_446_744_073_709_551_253,
    18_446_744_073_709_551_263,
    18_446_744_073_709_551_293,
    18_446_744_073_709_551_337,
    18_446_744_073_709_551_359,
    18_446_744_073_709_551_427,
    18_446_744_073_709_551_437,
    18_446_744_073_709_551_521,
    18_446_744_073_709_551_533,
    18_446_744_073_709_551_557,
];

/// Strong pseudoprimes to the leading prime bases, Carmichael numbers, and
/// squares of primes: all composite.
const HARD_COMPOSITES: [u64; 14] = [
    2_047,
    3_277,
    1_373_653,
    25_326_001,
    3_215_031_751,
    2_152_302_898_747,
    3_474_749_660_383,
    341_550_071_728_321,
    3_825_123_056_546_413_051,
    561,
    41_041,
    4_294_967_297,
    4_294_967_291 * 4_294_967_279,
    4_294_967_291 * 4_294_967_291,
];

#[test]
fn small_values() {
    let _test = verin_test_support::start();
    let primes: Vec<u64> = (0..60).filter(|&n| is_prime_u64(n)).collect();
    assert_eq!(
        primes,
        [
            2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59
        ]
    );
}

#[test]
fn primes_near_the_top() {
    let _test = verin_test_support::start();
    for prime in PRIMES_BELOW_2_64 {
        assert!(is_prime_u64(prime), "{prime}");
    }
    let first = PRIMES_BELOW_2_64[0];
    let count = (first..=u64::MAX).filter(|&n| is_prime_u64(n)).count();
    assert_eq!(count, PRIMES_BELOW_2_64.len());
    assert!(is_prime_u64((1 << 61) - 1));
    assert!(!is_prime_u64(u64::MAX));
}

#[test]
fn hard_composites() {
    let _test = verin_test_support::start();
    for n in HARD_COMPOSITES {
        assert!(!is_prime_u64(n), "{n}");
    }
}

/// Trial division decides primality for the sweep.
fn is_prime_by_trial_division(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    let mut divisor = 2;
    while divisor * divisor <= n {
        if n.is_multiple_of(divisor) {
            return false;
        }
        divisor += 1;
    }
    true
}

#[test]
fn agrees_with_trial_division_below_two_thousand() {
    let _test = verin_test_support::start();
    for n in 0..2_000 {
        assert_eq!(is_prime_u64(n), is_prime_by_trial_division(n), "{n}");
    }
}

#[test]
#[ignore = "slow: trial division of random values up to 2^40"]
fn sweep_against_trial_division() {
    let mut generator = Generator::new(30);
    for _ in 0..MANY_CASES {
        let n = generator.next_u64() >> 24;
        assert_eq!(is_prime_u64(n), is_prime_by_trial_division(n), "{n}");
    }
}
