//! Rationals: lowest terms, field laws, powers, and ordering.

use std::cmp::Ordering;

use verin_arithmetic::{ArithmeticError, Integer, Rational};
use verin_execution::InterruptKind;

use crate::support::{
    CASES, Generator, MANY_CASES, assert_rational_canonical, expired_run, integer, rational, run,
};

#[test]
fn construction_reduces_to_lowest_terms() {
    let value = rational(6, -4);
    assert_eq!(value.numerator(), &integer(-3));
    assert_eq!(value.denominator(), &integer(2));
    assert_eq!(rational(0, -7), Rational::ZERO);
    assert_eq!(rational(-8, -4), Rational::from_integer(integer(2)));
    assert!(rational(10, 5).is_integer());
    assert!(!rational(10, 4).is_integer());
    let big = rational(3 << 100, 6 << 90);
    assert_eq!(big, rational(1 << 10, 2));
    assert_eq!(
        rational(i64::MIN as i128, -1).numerator(),
        &Integer::from_u64(1 << 63)
    );
}

#[test]
fn machine_ratio_reduces_at_signed_boundaries() {
    let run = run();
    for (top, bottom) in [
        (0, -7),
        (6, -4),
        (i128::MIN, -1),
        (1, i128::MIN),
        (i128::MIN, i128::MIN),
        (i128::MAX - 1, i128::MAX - 3),
    ] {
        let expected = Rational::new(integer(top), integer(bottom), &run).unwrap();
        assert_eq!(Rational::from_i128_ratio(top, bottom).unwrap(), expected);
    }
    assert_eq!(
        Rational::from_i128_ratio(1, 0),
        Err(ArithmeticError::DivisionByZero)
    );
}

#[test]
fn batches_reduce_each_fraction_independently() {
    let run = run();
    let wide_factor = Integer::ONE.shift_left(257).add(&Integer::ONE);
    let denominator = wide_factor.multiply(&integer(35), &run).unwrap();
    let numerators = [0, -1, 2, -3, 5, -7, 11, -35, 105].map(integer);
    for denominator in [
        denominator.clone(),
        denominator.negate(),
        denominator.shift_left(76),
        Integer::ONE.shift_left(225),
    ] {
        let mut mixed = numerators.to_vec();
        mixed.push(denominator.shift_left(129).add(&integer(21)).negate());
        let mut with_multiple = mixed.clone();
        // A multiple must not cause the batch to overreduce other fractions.
        with_multiple.push(denominator.clone());
        for inputs in [mixed, with_multiple, vec![Integer::ZERO; 8]] {
            let expected = inputs
                .iter()
                .map(|n| Rational::new(n.clone(), denominator.clone(), &run).unwrap())
                .collect::<Vec<_>>();
            let reduced = Rational::with_common_denominator(inputs, &denominator, &run).unwrap();
            assert_eq!(reduced, expected);
        }
    }
    assert_eq!(
        Rational::with_common_denominator(numerators.to_vec(), &Integer::ZERO, &run),
        Err(ArithmeticError::DivisionByZero)
    );
}

#[test]
fn zero_denominator_is_an_error() {
    let result = Rational::new(Integer::ONE, Integer::ZERO, &run());
    assert_eq!(result, Err(ArithmeticError::DivisionByZero));
    assert_eq!(
        Rational::ZERO.reciprocal(),
        Err(ArithmeticError::DivisionByZero)
    );
    assert_eq!(
        Rational::ZERO.power(-1, &run()),
        Err(ArithmeticError::DivisionByZero)
    );
    assert_eq!(
        rational(1, 2).divide(&Rational::ZERO, &run()),
        Err(ArithmeticError::DivisionByZero)
    );
}

#[test]
fn known_sums_and_products() {
    let run = run();
    assert_eq!(
        rational(1, 2).add(&rational(1, 3), &run).unwrap(),
        rational(5, 6)
    );
    assert_eq!(
        rational(1, 6).add(&rational(1, 3), &run).unwrap(),
        rational(1, 2)
    );
    assert_eq!(
        rational(1, 6).add(&rational(-1, 6), &run).unwrap(),
        Rational::ZERO
    );
    assert_eq!(
        rational(3, 4).subtract(&rational(1, 4), &run).unwrap(),
        rational(1, 2)
    );
    assert_eq!(
        rational(2, 3).multiply(&rational(9, 4), &run).unwrap(),
        rational(3, 2)
    );
    assert_eq!(
        rational(-2, 3).divide(&rational(4, 9), &run).unwrap(),
        rational(-3, 2)
    );
    assert_eq!(rational(-2, 3).negate(), rational(2, 3));
    assert_eq!(rational(-2, 3).abs(), rational(2, 3));
    assert_eq!(rational(-2, 3).reciprocal().unwrap(), rational(-3, 2));
}

#[test]
fn powers_including_negative_exponents() {
    let run = run();
    assert_eq!(rational(-2, 3).power(3, &run).unwrap(), rational(-8, 27));
    assert_eq!(rational(-2, 3).power(-3, &run).unwrap(), rational(-27, 8));
    assert_eq!(rational(-2, 3).power(0, &run).unwrap(), Rational::ONE);
    assert_eq!(Rational::ZERO.power(0, &run).unwrap(), Rational::ONE);
    assert_eq!(
        rational(-1, 1).power(i64::MIN, &run).unwrap(),
        Rational::ONE
    );
    let big = rational(2, 3).power(-200, &run).unwrap();
    assert_eq!(big.numerator(), &integer(3).power(200, &run).unwrap());
    assert_eq!(big.denominator(), &integer(2).power(200, &run).unwrap());
}

fn check_field_laws(generator: &mut Generator, max_limbs: usize) {
    let run = run();
    let a = generator.rational(max_limbs, &run);
    let b = generator.rational(max_limbs, &run);
    let c = generator.rational(max_limbs, &run);
    let add = |x: &Rational, y: &Rational| x.add(y, &run).unwrap();
    let multiply = |x: &Rational, y: &Rational| x.multiply(y, &run).unwrap();

    for value in [
        &a,
        &add(&a, &b),
        &multiply(&a, &b),
        &a.subtract(&b, &run).unwrap(),
    ] {
        assert_rational_canonical(value, &run);
    }
    assert_eq!(add(&a, &b), add(&b, &a));
    assert_eq!(add(&add(&a, &b), &c), add(&a, &add(&b, &c)));
    assert_eq!(add(&a, &a.negate()), Rational::ZERO);
    assert_eq!(multiply(&a, &b), multiply(&b, &a));
    assert_eq!(
        multiply(&multiply(&a, &b), &c),
        multiply(&a, &multiply(&b, &c))
    );
    assert_eq!(
        multiply(&a, &add(&b, &c)),
        add(&multiply(&a, &b), &multiply(&a, &c))
    );
    if !a.is_zero() {
        assert_eq!(multiply(&a, &a.reciprocal().unwrap()), Rational::ONE);
        assert_eq!(multiply(&b, &a).divide(&a, &run).unwrap(), b);
    }
}

#[test]
fn field_laws_hold() {
    let mut generator = Generator::new(50);
    for _ in 0..CASES / 4 {
        check_field_laws(&mut generator, 2);
    }
}

#[test]
#[ignore = "slow sweep"]
fn field_laws_hold_many() {
    let mut generator = Generator::new(51);
    for _ in 0..MANY_CASES {
        check_field_laws(&mut generator, 6);
    }
}

#[test]
fn ordering_agrees_with_the_sign_of_the_difference() {
    let run = run();
    let mut generator = Generator::new(52);
    for _ in 0..CASES {
        let a = generator.rational(2, &run);
        let b = generator.rational(2, &run);
        let expected = match a.subtract(&b, &run).unwrap().signum() {
            -1 => Ordering::Less,
            0 => Ordering::Equal,
            _ => Ordering::Greater,
        };
        assert_eq!(a.cmp(&b), expected);
        assert_eq!(b.cmp(&a), expected.reverse());
    }
}

#[test]
fn ordering_of_known_values() {
    assert!(rational(1, 3) < rational(1, 2));
    assert!(rational(-1, 2) < rational(-1, 3));
    assert!(rational(-1, 2) < Rational::ZERO);
    assert!(rational(7, 2) > rational(3, 1));
    assert_eq!(rational(2, 4).cmp(&rational(1, 2)), Ordering::Equal);
}

#[test]
fn display() {
    assert_eq!(rational(-3, 6).to_string(), "-1/2");
    assert_eq!(rational(4, 2).to_string(), "2");
}

#[test]
fn big_arithmetic_stops_when_the_time_limit_has_passed() {
    // Unit numerators keep construction cheap; the 60-limb denominators make
    // both operations take the cancellable path.
    let mut generator = Generator::new(53);
    let unlimited = run();
    let a = Rational::new(Integer::ONE, generator.integer_of_length(60), &unlimited).unwrap();
    let b = Rational::new(integer(3), generator.integer_of_length(60), &unlimited).unwrap();
    let interrupt = a.add(&b, &expired_run()).unwrap_err();
    assert!(matches!(interrupt.kind, InterruptKind::TimeLimit { .. }));
    let interrupt = a.multiply(&b, &expired_run()).unwrap_err();
    assert!(matches!(interrupt.kind, InterruptKind::TimeLimit { .. }));
}
