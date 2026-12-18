//! Remainders of integers by machine words.

use verin_arithmetic::Integer;
use verin_number_theory::remainder_u64;

use crate::support::{CASES, Generator, integer, run};

#[test]
fn matches_floor_division() {
    let _test = verin_test_support::start();
    let mut generator = Generator::new(20);
    let run = run();
    for _ in 0..CASES {
        let value = generator.integer(3);
        let modulus = generator.sized_u64().max(1);
        let (_, expected) = value
            .divide_floor(&Integer::from_u64(modulus), &run)
            .unwrap();
        assert_eq!(Integer::from_u64(remainder_u64(&value, modulus)), expected);
    }
    assert_eq!(
        remainder_u64(&Integer::from_i64(i64::MIN), u64::MAX),
        i64::MAX as u64
    );
    assert_eq!(remainder_u64(&integer(-1), 7), 6);
    assert_eq!(remainder_u64(&integer(-14), 7), 0);
}

#[test]
#[should_panic(expected = "remainder by zero")]
fn zero_modulus_is_a_bug() {
    let _test = verin_test_support::start();
    remainder_u64(&integer(5), 0);
}
