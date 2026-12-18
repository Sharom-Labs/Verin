//! Arithmetic modulo a machine word.

use verin_number_theory::Modulus;

use crate::support::{CASES, Generator, MANY_CASES};

fn modulus(value: u64) -> Modulus {
    Modulus::new(value).unwrap()
}

/// Odd, even, tiny, and near-2^64 moduli.
fn moduli(generator: &mut Generator) -> Vec<Modulus> {
    vec![
        modulus(1),
        modulus(2),
        modulus(97),
        modulus(1 << 32),
        modulus(u64::MAX),
        modulus(18_446_744_073_709_551_557),
        modulus(generator.sized_u64().max(1)),
        modulus(generator.next_u64() | 1),
    ]
}

#[test]
fn zero_is_not_a_modulus() {
    let _test = verin_test_support::start();
    assert_eq!(Modulus::new(0), None);
}

#[test]
fn reduces_signed_values() {
    let _test = verin_test_support::start();
    let seven = modulus(7);
    assert_eq!(seven.reduce_signed(-1), 6);
    assert_eq!(seven.reduce_signed(i64::MIN), 6);
    assert_eq!(seven.reduce(100), 2);
}

fn check_against_u128(m: Modulus, a: u64, b: u64) {
    let value = m.value() as u128;
    let (a, b) = (m.reduce(a), m.reduce(b));
    assert_eq!(m.add(a, b) as u128, (a as u128 + b as u128) % value);
    assert_eq!(
        m.subtract(a, b) as u128,
        (a as u128 + value - b as u128) % value
    );
    assert_eq!(m.multiply(a, b) as u128, (a as u128 * b as u128) % value);
    assert_eq!(m.add(m.negate(a), a), 0);
}

#[test]
fn ring_operations_match_wide_arithmetic() {
    let _test = verin_test_support::start();
    let mut generator = Generator::new(1);
    for _ in 0..CASES {
        for m in moduli(&mut generator) {
            let a = generator.next_u64();
            let b = generator.next_u64();
            check_against_u128(m, a, b);
        }
    }
}

/// Powers by repeated multiplication for small exponents, and the power
/// law a^(x+y) = a^x a^y for large ones.
#[test]
fn powers_follow_the_exponent_laws() {
    let _test = verin_test_support::start();
    let mut generator = Generator::new(2);
    for _ in 0..CASES {
        for m in moduli(&mut generator) {
            let base = m.reduce(generator.next_u64());
            let mut expected = m.reduce(1);
            for exponent in 0..6 {
                assert_eq!(m.power(base, exponent), expected, "{m:?} {base} {exponent}");
                expected = m.multiply(expected, base);
            }
            let x = generator.next_u64() >> 1;
            let y = generator.next_u64() >> 1;
            assert_eq!(
                m.power(base, x + y),
                m.multiply(m.power(base, x), m.power(base, y))
            );
        }
    }
    assert_eq!(modulus(1).power(0, 0), 0);
    assert_eq!(modulus(5).power(0, 0), 1);
}

#[test]
fn fermat_little_theorem_for_a_large_prime() {
    let _test = verin_test_support::start();
    let p = modulus(18_446_744_073_709_551_557);
    let mut generator = Generator::new(3);
    for _ in 0..CASES {
        let a = p.reduce(generator.next_u64()).max(1);
        assert_eq!(p.power(a, p.value() - 1), 1);
    }
}

#[test]
fn inverses_exist_exactly_for_units() {
    let _test = verin_test_support::start();
    let mut generator = Generator::new(4);
    for _ in 0..CASES {
        for m in moduli(&mut generator) {
            let a = m.reduce(generator.next_u64());
            match m.inverse(a) {
                Some(inverse) => {
                    assert!(inverse < m.value());
                    assert_eq!(m.multiply(a, inverse), m.reduce(1));
                    assert_eq!(verin_number_theory::gcd_u64(a, m.value()), 1);
                }
                None => assert_ne!(verin_number_theory::gcd_u64(a, m.value()), 1),
            }
        }
    }
    assert_eq!(modulus(10).inverse(4), None);
    assert_eq!(modulus(10).inverse(3), Some(7));
    assert_eq!(modulus(10).divide(9, 3), Some(3));
    assert_eq!(modulus(1).inverse(0), Some(0));
}

#[test]
#[ignore = "slow: wide sweep of modular operations"]
fn sweep_ring_operations() {
    let mut generator = Generator::new(5);
    for _ in 0..MANY_CASES {
        for m in moduli(&mut generator) {
            let a = generator.next_u64();
            let b = generator.next_u64();
            check_against_u128(m, a, b);
            let base = m.reduce(a);
            let x = generator.next_u64() >> 1;
            let y = generator.next_u64() >> 1;
            assert_eq!(
                m.power(base, x + y),
                m.multiply(m.power(base, x), m.power(base, y))
            );
        }
    }
}
