//! Float: MPFR semantics on top of the dyadic layer, checked against stored
//! IEEE double references (53 bits) and the exact-rational reference.

use std::cmp::Ordering;

use cedar_arithmetic::{ArithmeticError, Dyadic, Float, Integer, Rounding};

use crate::reference::{ROUNDINGS, assert_correctly_rounded};
use crate::support::{FEW_CASES, Generator, integer, rational, run};

fn dyadic(mantissa: i128, exponent: i64) -> Dyadic {
    Dyadic::from_parts(integer(mantissa), exponent).unwrap()
}

/// Stored references: the IEEE double results of `sqrt(2.0)`, `1.0 / 3.0`,
/// and the literal `0.1`, which are correctly rounded to nearest.
#[test]
fn double_precision_references() {
    let run = run();
    let two = Float::from_integer(&integer(2), 53, Rounding::Nearest)
        .unwrap()
        .0;
    let (root, direction) = two.square_root(53, Rounding::Nearest, &run).unwrap();
    assert_eq!(root.value(), &dyadic(6369051672525773, -52));
    assert_eq!(direction, Ordering::Greater);
    assert_eq!(root.precision(), 53);
    let (root_down, direction) = two.square_root(53, Rounding::TowardZero, &run).unwrap();
    assert_eq!(root_down.value(), &dyadic(6369051672525772, -52));
    assert_eq!(direction, Ordering::Less);

    let one = Float::from_integer(&Integer::ONE, 53, Rounding::Nearest)
        .unwrap()
        .0;
    let three = Float::from_integer(&integer(3), 53, Rounding::Nearest)
        .unwrap()
        .0;
    let (third, direction) = one.divide(&three, 53, Rounding::Nearest, &run).unwrap();
    assert_eq!(third.value(), &dyadic(6004799503160661, -54));
    assert_eq!(direction, Ordering::Less);

    let (tenth, direction) =
        Float::from_rational(&rational(1, 10), 53, Rounding::Nearest, &run).unwrap();
    assert_eq!(tenth.value(), &dyadic(3602879701896397, -55));
    assert_eq!(direction, Ordering::Greater);
    let (tenth_down, _) =
        Float::from_rational(&rational(1, 10), 53, Rounding::TowardNegativeInfinity, &run).unwrap();
    assert_eq!(tenth_down.value(), &dyadic(7205759403792793, -56));
    // 0.1 + 0.2 != 0.3 in doubles: the sum rounds to 0x13333333333334 2^-54.
    let (fifth, _) = Float::from_rational(&rational(1, 5), 53, Rounding::Nearest, &run).unwrap();
    let (sum, _) = tenth.add(&fifth, 53, Rounding::Nearest).unwrap();
    assert_eq!(sum.value(), &dyadic(5404319552844596, -54));
}

#[test]
fn each_result_takes_the_requested_precision() {
    let run = run();
    let (x, _) = Float::from_rational(&rational(22, 7), 100, Rounding::Nearest, &run).unwrap();
    let (y, _) = x.round(10, Rounding::TowardZero).unwrap();
    assert_eq!(y.precision(), 10);
    assert!(y.value().mantissa().bit_length() <= 10);
    let (z, _) = x.multiply(&y, 7, Rounding::Nearest, &run).unwrap();
    assert_eq!(z.precision(), 7);
    assert_eq!(
        x.divide(
            &Float::from_integer(&Integer::ZERO, 5, Rounding::Nearest)
                .unwrap()
                .0,
            5,
            Rounding::Nearest,
            &run
        )
        .unwrap_err(),
        ArithmeticError::DivisionByZero
    );
    assert_eq!(
        Float::from_integer(&integer(-4), 5, Rounding::Nearest)
            .unwrap()
            .0
            .square_root(5, Rounding::Nearest, &run)
            .unwrap_err(),
        ArithmeticError::SquareRootOfNegative
    );
    assert_eq!(
        Float::new(&Dyadic::ONE, 0, Rounding::Nearest).unwrap_err(),
        ArithmeticError::ZeroPrecision
    );
}

#[test]
fn operations_are_correctly_rounded() {
    let run = run();
    let mut generator = Generator::new(401);
    for _ in 0..FEW_CASES / 2 {
        let precision = generator.precision();
        let (a, _) = Float::new(&generator.dyadic(2, 80), precision, Rounding::Nearest).unwrap();
        let (b, _) = Float::new(&generator.dyadic(2, 80), precision, Rounding::Nearest).unwrap();
        let target = generator.precision();
        let (x, y) = (a.value().to_rational(), b.value().to_rational());
        for rounding in ROUNDINGS {
            let check = |result: (Float, Ordering), exact| {
                assert_eq!(result.0.precision(), target);
                assert_correctly_rounded(
                    &(result.0.value().clone(), result.1),
                    &exact,
                    target,
                    rounding,
                    &run,
                );
            };
            check(
                a.add(&b, target, rounding).unwrap(),
                x.add(&y, &run).unwrap(),
            );
            check(
                a.subtract(&b, target, rounding).unwrap(),
                x.subtract(&y, &run).unwrap(),
            );
            check(
                a.multiply(&b, target, rounding, &run).unwrap(),
                x.multiply(&y, &run).unwrap(),
            );
            if !b.value().is_zero() {
                check(
                    a.divide(&b, target, rounding, &run).unwrap(),
                    x.divide(&y, &run).unwrap(),
                );
            }
        }
    }
}
