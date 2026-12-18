//! The sieve of Eratosthenes.

use verin_number_theory::{is_prime_u64, primes_up_to};

use crate::support::{expired_run, run};

#[test]
fn small_limits() {
    let _test = verin_test_support::start();
    let run = run();
    assert!(primes_up_to(0, &run).unwrap().is_empty());
    assert!(primes_up_to(1, &run).unwrap().is_empty());
    assert_eq!(primes_up_to(2, &run).unwrap(), [2]);
    assert_eq!(primes_up_to(3, &run).unwrap(), [2, 3]);
    assert_eq!(
        primes_up_to(30, &run).unwrap(),
        [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    );
    assert_eq!(primes_up_to(49, &run).unwrap().last(), Some(&47));
}

#[test]
fn agrees_with_the_primality_test() {
    let _test = verin_test_support::start();
    let primes = primes_up_to(3_000, &run()).unwrap();
    let expected: Vec<u64> = (0..=3_000).filter(|&n| is_prime_u64(n)).collect();
    assert_eq!(primes, expected);
}

/// π(10^6) = 78498 (stored reference).
#[test]
#[ignore = "slow: sieves to one million"]
fn prime_count_to_one_million() {
    assert_eq!(primes_up_to(1_000_000, &run()).unwrap().len(), 78_498);
}

#[test]
fn stops_when_the_run_expires() {
    let _test = verin_test_support::start();
    assert!(primes_up_to(1_000_000, &expired_run()).is_err());
}
