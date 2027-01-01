//! Ball square roots and integer powers.

use std::cmp::Ordering;

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Rational};
use verin_execution::Run;

use super::{ball, ball_with_points};
use crate::support::{CASES, FEW_CASES, Generator, MANY_CASES, rational, run};

/// Whether `sqrt(value)` lies in the ball, decided with exact squares.
fn contains_square_root(result: &Ball, value: &Rational, run: &Run) -> bool {
    let (lower, upper) = result.enclosure();
    let square = |x: &Rational| x.multiply(x, run).unwrap();
    let lower_ok = lower.signum() <= 0 || square(&lower) <= *value;
    let upper_ok = upper.signum() >= 0 && square(&upper) >= *value;
    lower_ok && upper_ok
}

fn check_square_root(generator: &mut Generator, run: &Run) {
    let (value, points) = ball_with_points(generator, run);
    let precision = generator.precision();
    match value.square_root(precision, run) {
        Ok(root) => {
            for point in &points {
                assert!(point.signum() >= 0);
                assert!(contains_square_root(&root, point, run), "root of {point}");
            }
        }
        Err(ArithmeticError::SquareRootOfNegative) => {
            let (_, upper) = value.enclosure();
            assert!(upper.signum() < 0);
        }
        Err(ArithmeticError::NotDetermined) => {
            let (lower, upper) = value.enclosure();
            assert!(lower.signum() < 0 && upper.signum() >= 0);
        }
        Err(error) => panic!("{error}"),
    }
}

#[test]
fn square_roots_contain_the_exact_roots() {
    let run = run();
    let mut generator = Generator::new(321);
    for _ in 0..CASES / 2 {
        check_square_root(&mut generator, &run);
    }
}

#[test]
#[ignore = "slow: thousands of exact rational checks"]
fn square_roots_contain_the_exact_roots_sweep() {
    let run = run();
    let mut generator = Generator::new(322);
    for _ in 0..MANY_CASES / 4 {
        check_square_root(&mut generator, &run);
    }
}

#[test]
fn square_root_edges() {
    let run = run();
    assert_eq!(
        ball(-3, 0, 1, 0).square_root(20, &run),
        Err(ArithmeticError::SquareRootOfNegative)
    );
    assert_eq!(
        ball(0, 0, 1, 0).square_root(20, &run),
        Err(ArithmeticError::NotDetermined)
    );
    assert_eq!(
        ball(-1, 0, 1, 0).square_root(20, &run),
        Err(ArithmeticError::NotDetermined)
    );
    assert_eq!(
        Ball::from_dyadic(Dyadic::ZERO).square_root(20, &run),
        Ok(Ball::from_dyadic(Dyadic::ZERO))
    );
    // [0, 2]: its roots are [0, sqrt(2)].
    let root = ball(1, 0, 1, 0).square_root(20, &run).unwrap();
    assert!(contains_square_root(&root, &Rational::ZERO, &run));
    assert!(contains_square_root(&root, &rational(2, 1), &run));
    // Exact squares stay exact.
    assert_eq!(
        ball(9, -4, 0, 0).square_root(10, &run),
        Ok(Ball::from_dyadic(super::dyadic(3, -2)))
    );
    let two = ball(2, 0, 0, 0).square_root(53, &run).unwrap();
    assert!(contains_square_root(&two, &rational(2, 1), &run));
    assert!(two.radius() <= &Dyadic::power_of_two(-52));
}

fn check_power(generator: &mut Generator, run: &Run) {
    let (value, points) = ball_with_points(generator, run);
    let precision = generator.precision();
    let exponent = generator.below(13) as i64 - 5;
    match value.power(exponent, precision, run) {
        Ok(result) => {
            for point in &points {
                let exact = point.power(exponent, run).unwrap();
                assert!(result.contains(&exact), "{point}^{exponent}");
            }
        }
        // Only negative powers divide: by the exact zero, or by a positive
        // power whose ball (widened by rounding at low precision) holds zero.
        Err(ArithmeticError::DivisionByZero) => {
            assert!(exponent < 0 && value.is_exact() && value.midpoint().is_zero());
        }
        Err(error) => {
            assert!(exponent < 0);
            assert_eq!(error, ArithmeticError::NotDetermined);
            let positive = value.power(-exponent, precision, run).unwrap();
            assert!(positive.contains_zero());
        }
    }
}

#[test]
fn powers_contain_the_exact_powers() {
    let run = run();
    let mut generator = Generator::new(323);
    for _ in 0..FEW_CASES {
        check_power(&mut generator, &run);
    }
}

#[test]
#[ignore = "slow: thousands of exact rational checks"]
fn powers_contain_the_exact_powers_sweep() {
    let run = run();
    let mut generator = Generator::new(324);
    for _ in 0..MANY_CASES / 4 {
        check_power(&mut generator, &run);
    }
}

#[test]
fn power_edges() {
    let run = run();
    let zero = Ball::from_dyadic(Dyadic::ZERO);
    assert_eq!(zero.power(0, 10, &run), Ok(Ball::from_dyadic(Dyadic::ONE)));
    assert_eq!(
        ball(0, 0, 1, -3).power(0, 10, &run),
        Ok(Ball::from_dyadic(Dyadic::ONE))
    );
    assert_eq!(
        zero.power(-1, 10, &run),
        Err(ArithmeticError::DivisionByZero)
    );
    assert_eq!(
        ball(0, 0, 1, -3).power(-2, 10, &run),
        Err(ArithmeticError::NotDetermined)
    );
    let cube = ball(3, -1, 0, 0).power(3, 10, &run).unwrap();
    assert_eq!(cube, Ball::from_dyadic(super::dyadic(27, -3)));
    let inverse = ball(3, 0, 0, 0).power(-2, 30, &run).unwrap();
    assert!(inverse.contains(&rational(1, 9)));
    assert_eq!(
        ball(1, 0, 1, -1).compare(&ball(1, 1, 0, 0)),
        Some(Ordering::Less)
    );
}

/// Exponents far apart: aligning the digits would take 2^57 bytes.
#[test]
fn distant_exponents_are_not_aligned() {
    let huge = ball(1, 1 << 60, 1, 0);
    let small = ball(1, 0, 1, -3);
    assert_eq!(huge.compare(&small), None);
    assert_eq!(small.compare(&huge), None);
    assert_eq!(ball(1, 0, 1, 1 << 60).compare(&small), None);
    assert_eq!(
        huge.square_root(10, &run()),
        Err(ArithmeticError::NotDetermined)
    );
    // Nothing has to be aligned with zero.
    let exact = Ball::from_dyadic(super::dyadic(1, 1 << 60));
    let zero = Ball::from_dyadic(Dyadic::ZERO);
    assert_eq!(exact.compare(&zero), Some(Ordering::Greater));
    assert_eq!(
        super::dyadic(1, 1 << 60).add(&Dyadic::ONE),
        Err(ArithmeticError::NotDetermined)
    );
}
