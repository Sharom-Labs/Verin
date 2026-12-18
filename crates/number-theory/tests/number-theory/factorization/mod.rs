//! Factorization of machine words.

mod pratt;

use verin_number_theory::{NumberTheoryError, U64Factorization, factor_u64};

use crate::support::{CASES, Generator, MANY_CASES, run};

#[test]
fn known_factorizations() {
    let _test = verin_test_support::start();
    let run = run();
    assert_eq!(factor_u64(1, &run).unwrap().factors(), []);
    assert_eq!(factor_u64(2, &run).unwrap().factors(), [(2, 1)]);
    assert_eq!(factor_u64(1 << 63, &run).unwrap().factors(), [(2, 63)]);
    assert_eq!(
        factor_u64(u64::MAX, &run).unwrap().factors(),
        [
            (3, 1),
            (5, 1),
            (17, 1),
            (257, 1),
            (641, 1),
            (65537, 1),
            (6_700_417, 1)
        ]
    );
    assert_eq!(
        factor_u64(600_851_475_143, &run).unwrap().factors(),
        [(71, 1), (839, 1), (1471, 1), (6857, 1)]
    );
    assert_eq!(
        factor_u64(18_446_744_073_709_551_557, &run)
            .unwrap()
            .factors(),
        [(18_446_744_073_709_551_557, 1)]
    );
    // 999983 and 1000003 are prime; the square needs the rho method.
    let n = 999_983 * 999_983 * 1_000_003;
    assert_eq!(
        factor_u64(n, &run).unwrap().factors(),
        [(999_983, 2), (1_000_003, 1)]
    );
    assert_eq!(
        factor_u64(0, &run),
        Err(NumberTheoryError::FactorizationOfZero)
    );
}

#[test]
fn random_factorizations_check() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(70);
    for _ in 0..CASES {
        // Up to 40 bits keeps the rho method well under a millisecond.
        let n = (generator.next_u64() >> 24).max(1);
        let factorization = factor_u64(n, &run).unwrap();
        assert_eq!(factorization.input(), n);
        assert!(factorization.check(), "{n}: {factorization:?}");
    }
}

#[test]
fn check_rejects_wrong_factorizations() {
    let _test = verin_test_support::start();
    let run = run();
    let good = factor_u64(360, &run).unwrap();
    assert!(good.check());
    assert_eq!(
        good,
        U64Factorization::from_parts(360, vec![(2, 3), (3, 2), (5, 1)])
    );
    for factors in [
        vec![(2, 3), (3, 2)],
        vec![(2, 3), (3, 2), (5, 1), (7, 0)],
        vec![(3, 2), (2, 3), (5, 1)],
        vec![(2, 2), (2, 1), (3, 2), (5, 1)],
        vec![(4, 1), (2, 1), (3, 2), (5, 1)],
        vec![(2, 3), (45, 1)],
        vec![(2, 64), (3, 2), (5, 1)],
    ] {
        assert!(!U64Factorization::from_parts(360, factors).check());
    }
    assert!(U64Factorization::from_parts(1, vec![]).check());
    assert!(!U64Factorization::from_parts(0, vec![]).check());
}

#[test]
#[ignore = "slow: factors random 64-bit values, including hard semiprimes"]
fn sweep_random_factorizations() {
    let run = run();
    let mut generator = Generator::new(71);
    for _ in 0..MANY_CASES / 10 {
        let n = generator.next_u64().max(1);
        assert!(factor_u64(n, &run).unwrap().check(), "{n}");
    }
    let semiprime = 4_294_967_291 * 4_294_967_279;
    assert_eq!(
        factor_u64(semiprime, &run).unwrap().factors(),
        [(4_294_967_279, 1), (4_294_967_291, 1)]
    );
}
