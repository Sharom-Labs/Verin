//! Representation, conversions, sign, and ordering.

mod arithmetic;
mod decimal;
mod gcd;
#[cfg(verin_gmp)]
mod gmp;
mod power;

use std::cmp::Ordering;

use verin_arithmetic::Integer;

use crate::support::{CASES, Generator, assert_canonical, from_limbs, integer, run};

#[test]
fn small_and_big_meet_at_the_i64_boundary() {
    assert_eq!(Integer::from_u64(i64::MAX as u64).to_i64(), Some(i64::MAX));
    assert_eq!(Integer::from_u64(1 << 63).to_i64(), None);
    assert_eq!(Integer::from_u64(1 << 63), from_limbs(false, &[1 << 63]));
    assert_eq!(integer(i64::MIN as i128).to_i64(), Some(i64::MIN));
    assert_eq!(integer(i64::MIN as i128 - 1).to_i64(), None);
    assert_eq!(
        integer(i64::MIN as i128 - 1),
        from_limbs(true, &[(1 << 63) + 1])
    );
    assert_eq!(integer(1 << 64), from_limbs(false, &[0, 1]));
    assert_eq!(integer(1 << 64).magnitude_limbs().as_ref(), &[0, 1]);
    assert_eq!(integer(-5).magnitude_limbs().as_ref(), &[5]);
    assert!(Integer::ZERO.magnitude_limbs().is_empty());
}

#[test]
fn negating_the_extremes_crosses_the_boundary() {
    let minimum = Integer::from_i64(i64::MIN);
    let negated = minimum.negate();
    assert_eq!(negated, Integer::from_u64(1 << 63));
    assert_eq!(negated.negate(), minimum);
    assert_eq!(minimum.abs(), negated);
    assert_eq!(
        Integer::from_i64(i64::MAX).negate(),
        Integer::from_i64(-i64::MAX)
    );
    assert_eq!(Integer::ZERO.negate(), Integer::ZERO);
}

#[test]
fn i128_conversions_round_trip() {
    for value in [
        0,
        1,
        -1,
        i64::MAX as i128 + 1,
        i64::MIN as i128 - 1,
        i128::MAX,
        i128::MIN,
    ] {
        let converted = integer(value);
        assert_canonical(&converted);
        assert_eq!(converted.to_i128(), Some(value));
    }
    let too_big = integer(i128::MAX).add(&Integer::ONE);
    assert_eq!(too_big.to_i128(), None);
    assert_eq!(integer(i128::MIN).subtract(&Integer::ONE).to_i128(), None);
    assert_eq!(integer(i128::MIN).to_i64(), None);
}

#[test]
fn i128_conversions_round_trip_on_random_values() {
    let mut generator = Generator::new(1);
    for _ in 0..CASES {
        let value = generator.i128_value();
        let converted = integer(value);
        assert_canonical(&converted);
        assert_eq!(converted.to_i128(), Some(value));
        assert_eq!(converted.to_i64(), i64::try_from(value).ok());
    }
}

#[test]
fn signum_abs_and_is_zero() {
    assert_eq!(Integer::ZERO.signum(), 0);
    assert!(Integer::ZERO.is_zero());
    assert_eq!(integer(-5).signum(), -1);
    assert_eq!(integer(1 << 100).signum(), 1);
    assert_eq!(integer(-(1 << 100)).signum(), -1);
    assert_eq!(integer(-(1 << 100)).abs(), integer(1 << 100));
    assert!(!integer(1 << 100).is_zero());
}

#[test]
fn bit_length_counts_magnitude_bits() {
    assert_eq!(Integer::ZERO.bit_length(), 0);
    assert_eq!(Integer::ONE.bit_length(), 1);
    assert_eq!(integer(-1).bit_length(), 1);
    assert_eq!(integer(255).bit_length(), 8);
    assert_eq!(integer(256).bit_length(), 9);
    assert_eq!(Integer::from_i64(i64::MIN).bit_length(), 64);
    assert_eq!(integer(1 << 64).bit_length(), 65);
    assert_eq!(integer(-(1 << 126)).bit_length(), 127);
    assert_eq!(from_limbs(false, &[0, 0, 1]).bit_length(), 129);
}

#[test]
fn bit_length_matches_i128() {
    let mut generator = Generator::new(2);
    for _ in 0..CASES {
        let value = generator.i128_value();
        let expected = 128 - value.unsigned_abs().leading_zeros() as u64;
        assert_eq!(integer(value).bit_length(), expected);
    }
}

#[test]
fn ordering_matches_i128() {
    let mut generator = Generator::new(3);
    for _ in 0..CASES {
        let left = generator.i128_value();
        let right = generator.i128_value();
        assert_eq!(
            integer(left).cmp(&integer(right)),
            left.cmp(&right),
            "{left} {right}"
        );
    }
}

#[test]
fn ordering_agrees_with_the_sign_of_the_difference() {
    let mut generator = Generator::new(4);
    for _ in 0..CASES {
        let left = generator.integer(4);
        let right = generator.integer(4);
        let expected = match left.subtract(&right).signum() {
            -1 => Ordering::Less,
            0 => Ordering::Equal,
            _ => Ordering::Greater,
        };
        assert_eq!(left.cmp(&right), expected);
        assert_eq!(right.cmp(&left), expected.reverse());
        assert_eq!(left == right, expected == Ordering::Equal);
    }
}

#[test]
fn big_values_order_around_small_ones() {
    let big = integer(1 << 80);
    let negative_big = big.negate();
    let small = Integer::from_i64(i64::MAX);
    assert!(negative_big < Integer::from_i64(i64::MIN));
    assert!(small < big);
    assert!(negative_big < big);
    assert!(integer(-(1 << 81)) < negative_big);
}

#[test]
fn results_keep_the_unique_representation() {
    let run = run();
    let mut generator = Generator::new(5);
    for _ in 0..CASES {
        let left = generator.integer(3);
        let right = generator.nonzero_integer(3);
        assert_canonical(&left.add(&right));
        assert_canonical(&left.subtract(&right));
        assert_canonical(&left.multiply(&right, &run).unwrap());
        let (quotient, remainder) = left.divide_floor(&right, &run).unwrap();
        assert_canonical(&quotient);
        assert_canonical(&remainder);
        assert_canonical(&left.gcd(&right, &run).unwrap());
        assert_canonical(&left.negate());
        // Equal values are equal however they were computed.
        assert_eq!(left.add(&right).subtract(&right), left);
    }
}

#[test]
fn display_matches_to_decimal() {
    let value = integer(-(1 << 100));
    assert_eq!(value.to_string(), value.to_decimal());
    assert_eq!(format!("{:?}", integer(-3)), "-3");
}
