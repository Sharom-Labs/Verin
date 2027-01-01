//! Integer roots and perfect powers.

use verin_arithmetic::Integer;
use verin_number_theory::{
    NumberTheoryError, integer_root, integer_square_root, perfect_power, perfect_power_u64,
    square_root_u64,
};

use crate::support::{CASES, Generator, integer, run};

#[test]
fn machine_square_roots() {
    let _test = verin_test_support::start();
    assert_eq!(square_root_u64(0), 0);
    assert_eq!(square_root_u64(1), 1);
    assert_eq!(square_root_u64(15), 3);
    assert_eq!(square_root_u64(16), 4);
    assert_eq!(square_root_u64(u64::MAX), u32::MAX as u64);
    let mut generator = Generator::new(50);
    for _ in 0..CASES * 4 {
        let n = generator.sized_u64();
        let root = square_root_u64(n) as u128;
        assert!(root * root <= n as u128 && (root + 1) * (root + 1) > n as u128);
    }
}

/// r = floor(n^(1/k)) exactly when r^k ≤ n < (r+1)^k.
fn check_root(n: &Integer, index: u32) {
    let run = run();
    let (root, exact) = integer_root(n, index, &run).unwrap();
    let magnitude = n.abs();
    let root_magnitude = root.abs();
    let power = root_magnitude.power(index, &run).unwrap();
    let next = root_magnitude
        .add(&Integer::ONE)
        .power(index, &run)
        .unwrap();
    assert!(power <= magnitude && magnitude < next, "{n} {index}");
    assert_eq!(exact, power == magnitude);
    assert!(root.is_zero() || root.is_negative() == n.is_negative());
}

#[test]
fn integer_roots_bracket_the_value() {
    let _test = verin_test_support::start();
    let mut generator = Generator::new(51);
    for _ in 0..CASES {
        let index = 1 + generator.below(7) as u32;
        let mut n = generator.integer(3);
        if index.is_multiple_of(2) {
            n = n.abs();
        }
        check_root(&n, index);
    }
}

#[test]
fn an_index_above_the_bit_length_is_answered_at_once() {
    let _test = verin_test_support::start();
    let run = run();
    let big = Integer::ONE.shift_left(64);
    let cases = [
        (integer(0), integer(0), true),
        (integer(1), integer(1), true),
        (integer(5), integer(1), false),
        (big.clone(), integer(1), false),
    ];
    for (n, root, exact) in cases {
        for index in [65, 4_000_000_000, u32::MAX] {
            let found = integer_root(&n, index, &run).unwrap();
            assert_eq!(found, (root.clone(), exact), "{n} {index}");
        }
    }
    let found = integer_root(&big.negate(), u32::MAX, &run).unwrap();
    assert_eq!(found, (integer(-1), false));
    // One below the bit length the root is 2, and exact.
    let found = integer_root(&big, 64, &run).unwrap();
    assert_eq!(found, (integer(2), true));
}

#[test]
fn exact_roots_are_recognized() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(52);
    for _ in 0..CASES {
        let base = generator.integer(2);
        let index = 2 + generator.below(5) as u32;
        let power = base.power(index, &run).unwrap();
        let (root, exact) = integer_root(&power, index, &run).unwrap();
        assert!(exact);
        if index.is_multiple_of(2) {
            assert_eq!(root, base.abs());
        } else {
            assert_eq!(root, base);
        }
        if index == 2 {
            assert_eq!(
                integer_square_root(&power, &run).unwrap(),
                (base.abs(), true)
            );
        }
    }
}

#[test]
fn invalid_roots_are_errors() {
    let _test = verin_test_support::start();
    let run = run();
    assert_eq!(
        integer_root(&integer(-4), 2, &run),
        Err(NumberTheoryError::EvenRootOfNegative)
    );
    assert_eq!(
        integer_root(&integer(4), 0, &run),
        Err(NumberTheoryError::ZeroRootIndex)
    );
    assert_eq!(
        integer_square_root(&integer(-1), &run),
        Err(NumberTheoryError::EvenRootOfNegative)
    );
    assert_eq!(
        integer_root(&integer(-27), 3, &run).unwrap(),
        (integer(-3), true)
    );
    assert_eq!(
        integer_root(&integer(-28), 3, &run).unwrap(),
        (integer(-3), false)
    );
}

#[test]
fn perfect_powers_take_the_largest_exponent() {
    let _test = verin_test_support::start();
    let run = run();
    assert_eq!(
        perfect_power(&integer(64), &run).unwrap(),
        Some((integer(2), 6))
    );
    assert_eq!(
        perfect_power(&integer(-64), &run).unwrap(),
        Some((integer(-4), 3))
    );
    assert_eq!(perfect_power(&integer(-4), &run).unwrap(), None);
    assert_eq!(perfect_power(&integer(1), &run).unwrap(), None);
    assert_eq!(perfect_power(&integer(0), &run).unwrap(), None);
    assert_eq!(perfect_power(&integer(72), &run).unwrap(), None);
    assert_eq!(
        perfect_power(&integer(36), &run).unwrap(),
        Some((integer(6), 2))
    );
    let big = integer(3).power(4 * 35, &run).unwrap();
    assert_eq!(perfect_power(&big, &run).unwrap(), Some((integer(3), 140)));
    let mixed = integer(12).power(15, &run).unwrap();
    assert_eq!(
        perfect_power(&mixed, &run).unwrap(),
        Some((integer(12), 15))
    );
    assert_eq!(perfect_power_u64(64), Some((2, 6)));
    assert_eq!(perfect_power_u64(1 << 63), Some((2, 63)));
    assert_eq!(perfect_power_u64(u64::MAX), None);
    assert_eq!(perfect_power_u64(1), None);
    assert_eq!(perfect_power_u64(3_u64.pow(40)), Some((3, 40)));
    assert_eq!(
        perfect_power_u64(4_294_967_291 * 4_294_967_291),
        Some((4_294_967_291, 2))
    );
}

#[test]
fn random_powers_round_trip() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(53);
    for _ in 0..CASES {
        let base = 2 + generator.below(1000);
        let exponent = 2 + generator.below(5) as u32;
        let n = base.pow(exponent);
        let (found_base, found_exponent) = perfect_power_u64(n).unwrap();
        assert_eq!(found_base.pow(found_exponent), n);
        assert_eq!(found_exponent % exponent, 0);
        let integer_result = perfect_power(&Integer::from_u64(n), &run).unwrap();
        assert_eq!(
            integer_result,
            Some((Integer::from_u64(found_base), found_exponent))
        );
    }
}
