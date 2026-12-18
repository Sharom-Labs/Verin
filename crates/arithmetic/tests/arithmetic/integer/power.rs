//! Powers.

use verin_arithmetic::Integer;
use verin_execution::InterruptKind;

use crate::support::{CASES, Generator, expired_run, from_limbs, integer, run};

#[test]
fn matches_i128_powers() {
    let run = run();
    let mut generator = Generator::new(40);
    for _ in 0..CASES {
        let base = generator.below(2001) as i128 - 1000;
        let exponent = generator.below(13) as u32;
        let expected = base.pow(exponent);
        assert_eq!(
            integer(base).power(exponent, &run).unwrap().to_i128(),
            Some(expected)
        );
    }
}

#[test]
fn edge_cases() {
    let run = run();
    assert_eq!(Integer::ZERO.power(0, &run).unwrap(), Integer::ONE);
    assert_eq!(Integer::ZERO.power(5, &run).unwrap(), Integer::ZERO);
    assert_eq!(integer(-1).power(u32::MAX, &run).unwrap(), integer(-1));
    assert_eq!(integer(-1).power(u32::MAX - 1, &run).unwrap(), Integer::ONE);
    assert_eq!(Integer::ONE.power(u32::MAX, &run).unwrap(), Integer::ONE);
    assert_eq!(integer(2).power(64, &run).unwrap(), integer(1 << 64));
    assert_eq!(integer(-2).power(127, &run).unwrap(), integer(i128::MIN));
    assert_eq!(
        integer(2).power(256, &run).unwrap(),
        from_limbs(false, &[0, 0, 0, 0, 1])
    );
}

#[test]
fn exponents_add_and_bases_multiply() {
    let run = run();
    let mut generator = Generator::new(41);
    for _ in 0..CASES / 4 {
        let a = generator.integer(2);
        let b = generator.integer(2);
        let m = generator.below(12) as u32;
        let n = generator.below(12) as u32;
        let power = |base: &Integer, exponent| base.power(exponent, &run).unwrap();
        let product = |x: &Integer, y: &Integer| x.multiply(y, &run).unwrap();
        assert_eq!(power(&a, m + n), product(&power(&a, m), &power(&a, n)));
        assert_eq!(
            power(&product(&a, &b), n),
            product(&power(&a, n), &power(&b, n))
        );
        assert_eq!(power(&power(&a, m), n), power(&a, m * n));
    }
}

#[test]
fn bit_length_of_a_power_of_two() {
    let run = run();
    assert_eq!(integer(2).power(5000, &run).unwrap().bit_length(), 5001);
    assert_eq!(integer(-4).power(1001, &run).unwrap().bit_length(), 2003);
}

#[test]
fn big_power_stops_when_the_time_limit_has_passed() {
    let interrupt = integer(3).power(100_000, &expired_run()).unwrap_err();
    assert!(matches!(interrupt.kind, InterruptKind::TimeLimit { .. }));
}
