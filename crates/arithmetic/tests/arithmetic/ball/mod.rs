//! Balls: construction, enclosures, membership, and three-valued
//! comparison.

mod arithmetic;
mod functions;

use std::cmp::Ordering;

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer, Rational};
use verin_execution::Run;

use crate::reference::power_of_two;
use crate::support::{CASES, Generator, integer, rational, run};

pub fn dyadic(mantissa: i128, exponent: i64) -> Dyadic {
    Dyadic::from_parts(integer(mantissa), exponent).unwrap()
}

pub fn ball(mantissa: i128, exponent: i64, radius_mantissa: i128, radius_exponent: i64) -> Ball {
    Ball::new(
        dyadic(mantissa, exponent),
        &dyadic(radius_mantissa, radius_exponent),
    )
    .unwrap()
}

/// A random ball around a random rational, and points it must stand for:
/// the rational and both endpoints.
pub fn ball_with_points(generator: &mut Generator, run: &Run) -> (Ball, Vec<Rational>) {
    let value = generator.rational(2, run);
    let precision = generator.precision();
    let mut result = Ball::from_rational(&value, precision, run).unwrap();
    if generator.coin() {
        // Widen it: a radius up to about 2^-20 of the value, or tiny.
        let radius = generator.dyadic(1, 0).abs();
        let shift = result.midpoint().exponent() - generator.below(60) as i64 - 20;
        let radius = radius.multiply_by_power_of_two(shift).unwrap();
        let wider = result.radius().add(&radius).unwrap();
        result = Ball::new(result.midpoint().clone(), &wider).unwrap();
    }
    let (lower, upper) = result.enclosure();
    (result, vec![value, lower, upper])
}

#[test]
fn construction() {
    let exact = Ball::from_dyadic(dyadic(3, -1));
    assert!(exact.is_exact());
    assert_eq!(exact.radius(), &Dyadic::ZERO);
    assert_eq!(
        Ball::new(Dyadic::ONE, &dyadic(-1, 0)),
        Err(ArithmeticError::NegativeRadius)
    );
    // Radii keep 30 bits, rounded up.
    let wide = Ball::new(Dyadic::ONE, &dyadic((1 << 40) + 1, -40)).unwrap();
    assert_eq!(wide.radius(), &dyadic((1 << 29) + 1, -29));
}

#[test]
fn integers_convert_tightly() {
    let small = Ball::from_integer(&integer(12345), 20).unwrap();
    assert!(small.is_exact());
    assert_eq!(small.midpoint(), &dyadic(12345, 0));
    // 2^70 + 1 at 53 bits: midpoint 2^70, radius exactly 1.
    let big = Ball::from_integer(&integer((1 << 70) + 1), 53).unwrap();
    assert_eq!(big.midpoint(), &Dyadic::power_of_two(70));
    assert_eq!(big.radius(), &Dyadic::ONE);
    assert!(big.contains(&Rational::from_integer(integer((1 << 70) + 1))));
}

#[test]
fn rationals_convert_tightly() {
    let run = run();
    let mut generator = Generator::new(301);
    for _ in 0..CASES {
        let value = generator.rational(2, &run);
        let precision = generator.precision();
        let result = Ball::from_rational(&value, precision, &run).unwrap();
        assert!(result.contains(&value));
        if value.denominator() == &Integer::ONE && value.numerator().bit_length() <= precision {
            assert!(result.is_exact());
        }
        if !result.is_exact() {
            // Within half a unit in the last place, plus radius rounding.
            let midpoint = result.midpoint();
            let top = midpoint.exponent() + midpoint.mantissa().bit_length() as i64;
            let half_unit = power_of_two(top - precision as i64 - 1, &run);
            let slack = Rational::from_integer(integer(1 << 30))
                .add(&Rational::ONE, &run)
                .unwrap()
                .divide(&Rational::from_integer(integer(1 << 30)), &run)
                .unwrap();
            let bound = half_unit.multiply(&slack, &run).unwrap();
            assert!(result.radius().to_rational() <= bound);
        }
    }
}

#[test]
fn enclosures_have_exact_endpoints() {
    let value = ball(3, -2, 1, -4);
    assert_eq!(value.enclosure(), (rational(11, 16), rational(13, 16)));
    assert!(value.contains(&rational(11, 16)));
    assert!(value.contains(&rational(13, 16)));
    assert!(!value.contains(&rational(14, 16)));
    assert!(!ball(1, 0, 1, -1).contains_zero());
    assert!(ball(1, 0, 1, 0).contains_zero());
    assert!(ball(-1, 0, 3, 0).contains_zero());
}

#[test]
fn comparisons_are_three_valued() {
    let one = Ball::from_dyadic(Dyadic::ONE);
    let near_one = ball(1, 0, 1, -10);
    let two = ball(2, 0, 1, -1);
    assert_eq!(one.compare(&two), Some(Ordering::Less));
    assert_eq!(two.compare(&one), Some(Ordering::Greater));
    assert_eq!(one.compare(&one.clone()), Some(Ordering::Equal));
    assert_eq!(one.compare(&near_one), None);
    assert_eq!(near_one.compare(&near_one.clone()), None);
    // Touching endpoints decide nothing.
    assert_eq!(ball(1, 0, 1, -1).compare(&ball(2, 0, 1, -1)), None);
}

#[test]
fn comparisons_agree_with_enclosures() {
    let run = run();
    let mut generator = Generator::new(302);
    for _ in 0..CASES {
        let (left, _) = ball_with_points(&mut generator, &run);
        let (right, _) = if generator.coin() {
            ball_with_points(&mut generator, &run)
        } else {
            // A nearby ball, so overlaps are common.
            let shift = Ball::new(Dyadic::ZERO, left.radius()).unwrap();
            (left.add(&shift, 200).unwrap(), Vec::new())
        };
        let (left_lower, left_upper) = left.enclosure();
        let (right_lower, right_upper) = right.enclosure();
        let expected = if left_upper < right_lower {
            Some(Ordering::Less)
        } else if left_lower > right_upper {
            Some(Ordering::Greater)
        } else if left.is_exact() && right.is_exact() && left_lower == right_lower {
            Some(Ordering::Equal)
        } else {
            None
        };
        assert_eq!(left.compare(&right), expected);
    }
}
