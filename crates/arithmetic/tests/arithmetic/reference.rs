//! Independent references for rounding, computed with exact rationals only:
//! a result is checked against the exact value rounded here, never against
//! the library's own rounding.

use std::cmp::Ordering;

use cedar_arithmetic::{Dyadic, Integer, Rational, Rounding};
use cedar_execution::Run;

pub const ROUNDINGS: [Rounding; 4] = [
    Rounding::Nearest,
    Rounding::TowardZero,
    Rounding::TowardPositiveInfinity,
    Rounding::TowardNegativeInfinity,
];

/// `2^exponent` as a rational.
pub fn power_of_two(exponent: i64, _run: &Run) -> Rational {
    let bits = exponent.unsigned_abs();
    let mut limbs = vec![0u64; (bits / 64) as usize + 1];
    limbs[(bits / 64) as usize] = 1 << (bits % 64);
    let value = Rational::from_integer(Integer::from_sign_and_limbs(false, limbs));
    if exponent >= 0 {
        value
    } else {
        value.reciprocal().unwrap()
    }
}

/// `floor(log2(value))` for a positive rational.
pub fn floor_log2(value: &Rational, run: &Run) -> i64 {
    let mut estimate =
        value.numerator().bit_length() as i64 - value.denominator().bit_length() as i64;
    // 2^estimate is within a factor of 2 of the value either way.
    while power_of_two(estimate, run) > *value {
        estimate -= 1;
    }
    while power_of_two(estimate + 1, run) <= *value {
        estimate += 1;
    }
    estimate
}

/// The exact value rounded to `precision` significant bits, and how the
/// rounded value compares with it.
pub fn round(
    value: &Rational,
    precision: u64,
    rounding: Rounding,
    run: &Run,
) -> (Rational, Ordering) {
    if value.is_zero() {
        return (Rational::ZERO, Ordering::Equal);
    }
    let negative = value.signum() < 0;
    let magnitude = value.abs();
    // 2^(precision - 1) <= magnitude / 2^exponent < 2^precision.
    let exponent = floor_log2(&magnitude, run) - precision as i64 + 1;
    let unit = power_of_two(exponent, run);
    let scaled = magnitude.divide(&unit, run).unwrap();
    let (floor, _) = scaled
        .numerator()
        .divide_floor(scaled.denominator(), run)
        .unwrap();
    let fraction = scaled
        .subtract(&Rational::from_integer(floor.clone()), run)
        .unwrap();
    let half = Rational::new(Integer::ONE, Integer::from_i64(2), run).unwrap();
    let inexact = !fraction.is_zero();
    let up = match rounding {
        Rounding::Nearest => {
            fraction > half
                || (fraction == half
                    && floor.divide_floor(&Integer::from_i64(2), run).unwrap().1 == Integer::ONE)
        }
        Rounding::TowardZero => false,
        Rounding::TowardPositiveInfinity => inexact && !negative,
        Rounding::TowardNegativeInfinity => inexact && negative,
    };
    let rounded_magnitude = if up { floor.add(&Integer::ONE) } else { floor };
    let mut rounded = Rational::from_integer(rounded_magnitude)
        .multiply(&unit, run)
        .unwrap();
    if negative {
        rounded = rounded.negate();
    }
    let direction = rounded.cmp(value);
    (rounded, direction)
}

/// Checks a library result against the reference rounding of `exact`.
pub fn assert_correctly_rounded(
    result: &(Dyadic, Ordering),
    exact: &Rational,
    precision: u64,
    rounding: Rounding,
    run: &Run,
) {
    let (expected, direction) = round(exact, precision, rounding, run);
    assert_eq!(
        result.0.to_rational(),
        expected,
        "value of {exact} at {precision} bits, {rounding:?}"
    );
    assert_eq!(
        result.1, direction,
        "direction of {exact} at {precision} bits, {rounding:?}"
    );
    assert!(
        result.0.mantissa().bit_length() <= precision,
        "{precision} bits"
    );
}
