//! Greatest common divisors with Bézout coefficients.

use verin_arithmetic::Integer;
use verin_number_theory::{extended_gcd, extended_gcd_u64, gcd_u64};

use crate::support::{CASES, Generator, expired_run, integer, run};

#[test]
fn known_values() {
    let _test = verin_test_support::start();
    assert_eq!(gcd_u64(0, 0), 0);
    assert_eq!(gcd_u64(12, 18), 6);
    assert_eq!(gcd_u64(u64::MAX, 0), u64::MAX);
    assert_eq!(extended_gcd_u64(0, 0), (0, 0, 0));
    assert_eq!(extended_gcd_u64(0, 5).0, 5);
    let run = run();
    let (g, _, _) = extended_gcd(&integer(-12), &integer(18), &run).unwrap();
    assert_eq!(g, integer(6));
    assert_eq!(
        extended_gcd(&Integer::ZERO, &Integer::ZERO, &run).unwrap(),
        (Integer::ZERO, Integer::ZERO, Integer::ZERO)
    );
}

#[test]
fn bezout_identity_on_machine_words() {
    let _test = verin_test_support::start();
    let mut generator = Generator::new(10);
    for _ in 0..CASES * 4 {
        let a = generator.sized_u64();
        let b = generator.sized_u64();
        let (g, s, t) = extended_gcd_u64(a, b);
        assert_eq!(g, gcd_u64(a, b));
        assert_eq!(s * a as i128 + t * b as i128, g as i128);
        if g != 0 {
            assert_eq!(a % g, 0);
            assert_eq!(b % g, 0);
            assert_eq!(gcd_u64(a / g, b / g), 1);
        }
    }
}

#[test]
fn bezout_identity_on_integers() {
    let _test = verin_test_support::start();
    let mut generator = Generator::new(11);
    let run = run();
    for _ in 0..CASES {
        let common = generator.integer(1);
        let a = generator.integer(2).multiply(&common, &run).unwrap();
        let b = generator.integer(2).multiply(&common, &run).unwrap();
        let (g, s, t) = extended_gcd(&a, &b, &run).unwrap();
        assert_eq!(g, a.gcd(&b, &run).unwrap());
        let combination = s
            .multiply(&a, &run)
            .unwrap()
            .add(&t.multiply(&b, &run).unwrap());
        assert_eq!(combination, g);
    }
}

#[test]
fn stops_when_the_run_expires() {
    let _test = verin_test_support::start();
    let a = integer(1 << 100).add(&Integer::ONE);
    assert!(extended_gcd(&a, &integer(3 << 90), &expired_run()).is_err());
}
