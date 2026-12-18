//! Baillie–PSW beyond 2^64, against stored values.

use verin_arithmetic::Integer;
use verin_number_theory::{Primality, is_prime_u64, primality};

use crate::support::{CASES, Generator, expired_run, integer, mersenne, parse, run};

#[test]
fn below_two_to_the_64_is_exact() {
    let _test = verin_test_support::start();
    let run = run();
    assert_eq!(primality(&integer(-7), &run).unwrap(), Primality::NotPrime);
    assert_eq!(
        primality(&Integer::ZERO, &run).unwrap(),
        Primality::NotPrime
    );
    assert_eq!(primality(&Integer::ONE, &run).unwrap(), Primality::NotPrime);
    assert_eq!(primality(&integer(2), &run).unwrap(), Primality::Prime);
    let largest = Integer::from_u64(18_446_744_073_709_551_557);
    assert_eq!(primality(&largest, &run).unwrap(), Primality::Prime);
    let mut generator = Generator::new(40);
    for _ in 0..CASES {
        let n = generator.next_u64();
        let expected = if is_prime_u64(n) {
            Primality::Prime
        } else {
            Primality::NotPrime
        };
        assert_eq!(primality(&Integer::from_u64(n), &run).unwrap(), expected);
    }
}

#[test]
fn a_mersenne_prime_is_a_probable_prime() {
    let _test = verin_test_support::start();
    assert_eq!(
        primality(&mersenne(89), &run()).unwrap(),
        Primality::ProbablePrime
    );
}

#[test]
#[ignore = "slow: Baillie-PSW on 107- and 127-bit Mersenne primes"]
fn larger_mersenne_primes_are_probable_primes() {
    let run = run();
    for exponent in [107, 127] {
        assert_eq!(
            primality(&mersenne(exponent), &run).unwrap(),
            Primality::ProbablePrime,
            "2^{exponent} - 1"
        );
    }
}

/// Composite Mersenne and Fermat numbers are strong pseudoprimes to base 2,
/// so only the Lucas half of the test rejects them.
#[test]
fn base_two_pseudoprimes_are_rejected() {
    let _test = verin_test_support::start();
    let run = run();
    // 2^67 - 1 = 193707721 * 761838257287.
    assert_eq!(primality(&mersenne(67), &run).unwrap(), Primality::NotPrime);
    // 2^64 + 1 = 274177 * 67280421310721.
    let fermat_six = Integer::from_u64(u64::MAX).add(&integer(2));
    assert_eq!(primality(&fermat_six, &run).unwrap(), Primality::NotPrime);
    let fermat_seven = integer(1 << 127)
        .multiply(&integer(2), &run)
        .unwrap()
        .add(&Integer::ONE);
    assert_eq!(primality(&fermat_seven, &run).unwrap(), Primality::NotPrime);
}

#[test]
fn products_and_squares_are_rejected() {
    let _test = verin_test_support::start();
    let run = run();
    let p = mersenne(61);
    let q = mersenne(89);
    assert_eq!(
        primality(&p.multiply(&q, &run).unwrap(), &run).unwrap(),
        Primality::NotPrime
    );
    assert_eq!(
        primality(&q.multiply(&q, &run).unwrap(), &run).unwrap(),
        Primality::NotPrime
    );
}

#[test]
fn carmichael_numbers_are_rejected() {
    let _test = verin_test_support::start();
    let run = run();
    // A Carmichael number above 2^64: (6k+1)(12k+1)(18k+1) for k = 250180,
    // = 1501081 * 3002161 * 4503241, all three prime (stored reference).
    let carmichael = parse("20293796286020108881");
    assert_eq!(primality(&carmichael, &run).unwrap(), Primality::NotPrime);
}

#[test]
fn stops_when_the_run_expires() {
    let _test = verin_test_support::start();
    assert!(primality(&mersenne(127), &expired_run()).is_err());
}
