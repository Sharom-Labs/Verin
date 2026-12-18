//! Correct rounding: every result equals the exact rational result rounded
//! by the independent reference, in all four rounding modes, with the
//! matching direction.

use std::cmp::Ordering;

use verin_arithmetic::{ArithmeticError, Dyadic, Integer, Rational, Rounding};
use verin_execution::Run;

use crate::reference::{ROUNDINGS, assert_correctly_rounded, floor_log2, power_of_two};
use crate::support::{FEW_CASES, Generator, MANY_CASES, integer, rational, run};

fn dyadic(mantissa: i128, exponent: i64) -> Dyadic {
    Dyadic::from_parts(integer(mantissa), exponent).unwrap()
}

#[test]
fn known_roundings() {
    use Rounding::*;
    // 11 = 1011b at 3 bits: between 10 and 12, nearer 12.
    let eleven = dyadic(11, 0);
    assert_eq!(
        eleven.round(3, Nearest).unwrap(),
        (dyadic(12, 0), Ordering::Greater)
    );
    assert_eq!(
        eleven.round(3, TowardZero).unwrap(),
        (dyadic(10, 0), Ordering::Less)
    );
    assert_eq!(
        eleven.negate().round(3, TowardPositiveInfinity).unwrap(),
        (dyadic(-10, 0), Ordering::Greater)
    );
    assert_eq!(
        eleven.negate().round(3, TowardNegativeInfinity).unwrap(),
        (dyadic(-12, 0), Ordering::Less)
    );
    // Ties go to the even neighbor: at 3 bits, 9 = 1001b lies halfway
    // between 8 = 100b and 10 = 101b, and 13 = 1101b between 12 = 110b and
    // 14 = 111b.
    assert_eq!(
        dyadic(9, 0).round(3, Nearest).unwrap(),
        (dyadic(8, 0), Ordering::Less)
    );
    assert_eq!(
        dyadic(13, 0).round(3, Nearest).unwrap(),
        (dyadic(12, 0), Ordering::Less)
    );
    // Rounding up can carry into a new binade: 15 -> 16 at 3 bits.
    assert_eq!(
        dyadic(15, 0).round(3, Nearest).unwrap(),
        (dyadic(1, 4), Ordering::Greater)
    );
    // Short values are exact.
    assert_eq!(
        dyadic(5, -9).round(3, TowardZero).unwrap(),
        (dyadic(5, -9), Ordering::Equal)
    );
}

#[test]
fn scaling_exponents_must_not_wrap() {
    let run = run();
    assert_eq!(
        dyadic(1, i64::MAX).divide_rounded(&dyadic(3, i64::MIN), u64::MAX, Rounding::Nearest, &run),
        Err(ArithmeticError::ExponentOutOfRange)
    );
    assert_eq!(
        dyadic(3, 0).square_root_rounded(1_u64 << 63, Rounding::Nearest, &run),
        Err(ArithmeticError::ExponentOutOfRange)
    );
}

#[test]
fn errors_are_explicit() {
    let run = run();
    let one = Dyadic::ONE;
    assert_eq!(
        one.round(0, Rounding::Nearest),
        Err(ArithmeticError::ZeroPrecision)
    );
    assert_eq!(
        one.add_rounded(&one, 0, Rounding::Nearest),
        Err(ArithmeticError::ZeroPrecision)
    );
    assert_eq!(
        one.divide_rounded(&Dyadic::ZERO, 10, Rounding::Nearest, &run),
        Err(ArithmeticError::DivisionByZero)
    );
    assert_eq!(
        one.negate()
            .square_root_rounded(10, Rounding::Nearest, &run),
        Err(ArithmeticError::SquareRootOfNegative)
    );
    assert_eq!(
        Dyadic::ZERO.square_root_rounded(10, Rounding::Nearest, &run),
        Ok((Dyadic::ZERO, Ordering::Equal))
    );
}

#[test]
fn known_quotients_and_roots() {
    let run = run();
    // 1/3 at 4 bits: 0.0101010...b -> 0.01011b = 11/32 (nearest).
    assert_eq!(
        Dyadic::ONE
            .divide_rounded(&dyadic(3, 0), 4, Rounding::Nearest, &run)
            .unwrap(),
        (dyadic(11, -5), Ordering::Greater)
    );
    // sqrt(2) at 8 bits: 1.0110101 = 181/128 (nearest, below).
    assert_eq!(
        dyadic(2, 0)
            .square_root_rounded(8, Rounding::Nearest, &run)
            .unwrap(),
        (dyadic(181, -7), Ordering::Less)
    );
    // Exact roots are exact, also with odd exponents.
    assert_eq!(
        dyadic(9, -4)
            .square_root_rounded(2, Rounding::TowardZero, &run)
            .unwrap(),
        (dyadic(3, -2), Ordering::Equal)
    );
    assert_eq!(
        Dyadic::from_rational(&rational(1, 10), 4, Rounding::Nearest, &run).unwrap(),
        (dyadic(13, -7), Ordering::Greater)
    );
}

#[test]
fn rounding_across_the_signed_word_boundary() {
    let run = run();
    for precision in [63, 64] {
        // A halfway carry into the next binade, and a quotient whose guard
        // bits look like a tie with even retained part but whose tail is nonzero.
        for sign in [1, -1] {
            let tie = dyadic(sign * ((1_i128 << (precision + 1)) - 1), -1);
            let above = rational(sign * ((17_i128 << (precision - 1)) + 9), 17);
            for mode in ROUNDINGS {
                assert_correctly_rounded(
                    &tie.round(precision, mode).unwrap(),
                    &tie.to_rational(),
                    precision,
                    mode,
                    &run,
                );
                assert_correctly_rounded(
                    &Dyadic::from_rational(&above, precision, mode, &run).unwrap(),
                    &above,
                    precision,
                    mode,
                    &run,
                );
            }
        }
    }
}

fn check_binary_operations(generator: &mut Generator, exponent_range: i64, run: &Run) {
    let a = generator.dyadic(3, exponent_range);
    let b = generator.dyadic(3, exponent_range);
    let precision = generator.precision();
    let (x, y) = (a.to_rational(), b.to_rational());
    for rounding in ROUNDINGS {
        assert_correctly_rounded(
            &a.round(precision, rounding).unwrap(),
            &x,
            precision,
            rounding,
            run,
        );
        assert_correctly_rounded(
            &a.add_rounded(&b, precision, rounding).unwrap(),
            &x.add(&y, run).unwrap(),
            precision,
            rounding,
            run,
        );
        assert_correctly_rounded(
            &a.subtract_rounded(&b, precision, rounding).unwrap(),
            &x.subtract(&y, run).unwrap(),
            precision,
            rounding,
            run,
        );
        assert_correctly_rounded(
            &a.multiply_rounded(&b, precision, rounding, run).unwrap(),
            &x.multiply(&y, run).unwrap(),
            precision,
            rounding,
            run,
        );
        if !b.is_zero() {
            assert_correctly_rounded(
                &a.divide_rounded(&b, precision, rounding, run).unwrap(),
                &x.divide(&y, run).unwrap(),
                precision,
                rounding,
                run,
            );
        }
    }
}

#[test]
fn binary_operations_are_correctly_rounded() {
    let run = run();
    let mut generator = Generator::new(201);
    for _ in 0..FEW_CASES {
        check_binary_operations(&mut generator, 100, &run);
    }
}

#[test]
#[ignore = "slow: thousands of exact rational references"]
fn binary_operations_are_correctly_rounded_sweep() {
    let run = run();
    let mut generator = Generator::new(202);
    for _ in 0..MANY_CASES / 10 {
        check_binary_operations(&mut generator, 300, &run);
    }
}

fn check_far_apart_sum(generator: &mut Generator, run: &Run) {
    // The smaller addend is reduced to a sticky bit when it lies below the
    // larger one's last bit and the rounding grid; values just around that
    // threshold check the reduction.
    let large = generator.nonzero_dyadic(2, 20);
    let precision = generator.precision();
    let gap = precision as i64 + generator.below(200) as i64 - 60;
    let small_exponent = large.exponent() - gap - 64;
    let mut small = generator.nonzero_dyadic(1, 0);
    small = Dyadic::from_parts(small.mantissa().clone(), small_exponent).unwrap();
    let exact = large.to_rational().add(&small.to_rational(), run).unwrap();
    for rounding in ROUNDINGS {
        assert_correctly_rounded(
            &large.add_rounded(&small, precision, rounding).unwrap(),
            &exact,
            precision,
            rounding,
            run,
        );
        assert_correctly_rounded(
            &small.add_rounded(&large, precision, rounding).unwrap(),
            &exact,
            precision,
            rounding,
            run,
        );
    }
}

#[test]
fn far_apart_addends_round_correctly() {
    let run = run();
    let mut generator = Generator::new(203);
    for _ in 0..FEW_CASES {
        check_far_apart_sum(&mut generator, &run);
    }
}

#[test]
#[ignore = "slow: thousands of exact rational references"]
fn far_apart_addends_round_correctly_sweep() {
    let run = run();
    let mut generator = Generator::new(204);
    for _ in 0..MANY_CASES / 10 {
        check_far_apart_sum(&mut generator, &run);
    }
}

#[test]
fn huge_exponent_gaps_cost_nothing() {
    // 2^(2^60) + 2^-(2^60) would need 2^61 bits exactly; rounded, it is a
    // sticky bit.
    let huge = Dyadic::power_of_two(1 << 60);
    let tiny = Dyadic::power_of_two(-(1 << 60));
    use Rounding::*;
    assert_eq!(
        huge.add_rounded(&tiny, 53, Nearest).unwrap(),
        (huge.clone(), Ordering::Less)
    );
    let (up, direction) = huge.add_rounded(&tiny, 53, TowardPositiveInfinity).unwrap();
    assert_eq!(direction, Ordering::Greater);
    assert_eq!(
        up,
        Dyadic::from_parts(integer((1 << 52) + 1), (1 << 60) - 52).unwrap()
    );
    let (down, direction) = huge.subtract_rounded(&tiny, 53, TowardZero).unwrap();
    assert_eq!(direction, Ordering::Less);
    assert_eq!(
        down,
        Dyadic::from_parts(integer((1 << 53) - 1), (1 << 60) - 53).unwrap()
    );
}

/// Checks the defining property of a rounded square root with exact
/// squares: the result's neighbors (or the midpoints to them) bracket the
/// radicand on the correct sides.
fn assert_square_root_correctly_rounded(
    result: &(Dyadic, Ordering),
    radicand: &Rational,
    precision: u64,
    rounding: Rounding,
    run: &Run,
) {
    let (root, direction) = result;
    if radicand.is_zero() {
        assert_eq!(result, &(Dyadic::ZERO, Ordering::Equal));
        return;
    }
    assert!(root.mantissa().bit_length() <= precision);
    let r = root.to_rational();
    let square = r.multiply(&r, run).unwrap();
    assert_eq!(*direction, square.cmp(radicand), "direction");
    // Gaps to the neighbors at this precision.
    let top = root.exponent() + root.mantissa().bit_length() as i64;
    let gap_up = power_of_two(top - precision as i64, run);
    let is_power_of_two = root.mantissa() == &Integer::ONE;
    let gap_down = if is_power_of_two {
        power_of_two(top - 1 - precision as i64, run)
    } else {
        gap_up.clone()
    };
    let half = rational(1, 2);
    let squared = |value: &Rational| value.multiply(value, run).unwrap();
    let above = |gap: &Rational| squared(&r.add(gap, run).unwrap());
    let below = |gap: &Rational| squared(&r.subtract(gap, run).unwrap());
    match rounding {
        Rounding::TowardZero | Rounding::TowardNegativeInfinity => {
            assert!(square <= *radicand && above(&gap_up) > *radicand);
        }
        Rounding::TowardPositiveInfinity => {
            assert!(square >= *radicand && below(&gap_down) < *radicand);
        }
        Rounding::Nearest => {
            let low = below(&gap_down.multiply(&half, run).unwrap());
            let high = above(&gap_up.multiply(&half, run).unwrap());
            assert!(
                low <= *radicand && *radicand <= high,
                "nearest: root {root:?} of {radicand} at {precision} bits"
            );
            if low == *radicand || high == *radicand {
                // A tie between the neighbors below and above the exact
                // root: the one whose last bit (in the exact root's binade)
                // is even wins, so the result is above exactly when the
                // neighbor below is odd.
                let below_neighbor = if *direction == Ordering::Less {
                    r.clone()
                } else {
                    r.subtract(&gap_down, run).unwrap()
                };
                let below_top = floor_log2(&below_neighbor, run) + 1;
                let scale = power_of_two(precision as i64 - below_top, run);
                let scaled = below_neighbor.multiply(&scale, run).unwrap();
                assert!(scaled.is_integer());
                let (_, parity) = scaled
                    .numerator()
                    .divide_floor(&Integer::from_i64(2), run)
                    .unwrap();
                assert_eq!(
                    *direction == Ordering::Greater,
                    parity == Integer::ONE,
                    "tie to even"
                );
            }
        }
    }
}

fn check_square_root(generator: &mut Generator, run: &Run) {
    let value = generator.dyadic(3, 100).abs();
    let precision = generator.precision();
    for rounding in ROUNDINGS {
        let result = value.square_root_rounded(precision, rounding, run).unwrap();
        assert_square_root_correctly_rounded(
            &result,
            &value.to_rational(),
            precision,
            rounding,
            run,
        );
    }
}

#[test]
fn square_roots_are_correctly_rounded() {
    let run = run();
    let mut generator = Generator::new(205);
    for _ in 0..FEW_CASES / 2 {
        check_square_root(&mut generator, &run);
    }
    // Perfect squares, including ties: (2k + 1)^2 at precision bits(k) + 1.
    for root in [3i128, 5, (1 << 40) | 1] {
        let value = dyadic(root * root, -6);
        for precision in [1, 2, 40] {
            for rounding in ROUNDINGS {
                let result = value
                    .square_root_rounded(precision, rounding, &run)
                    .unwrap();
                assert_square_root_correctly_rounded(
                    &result,
                    &value.to_rational(),
                    precision,
                    rounding,
                    &run,
                );
            }
        }
    }
}

#[test]
#[ignore = "slow: thousands of exact rational references"]
fn square_roots_are_correctly_rounded_sweep() {
    let run = run();
    let mut generator = Generator::new(206);
    for _ in 0..MANY_CASES / 10 {
        check_square_root(&mut generator, &run);
    }
}

#[test]
fn rationals_round_correctly() {
    let run = run();
    let mut generator = Generator::new(207);
    for _ in 0..2 * FEW_CASES {
        let value = generator.rational(2, &run);
        let precision = generator.precision();
        for rounding in ROUNDINGS {
            assert_correctly_rounded(
                &Dyadic::from_rational(&value, precision, rounding, &run).unwrap(),
                &value,
                precision,
                rounding,
                &run,
            );
        }
    }
}
