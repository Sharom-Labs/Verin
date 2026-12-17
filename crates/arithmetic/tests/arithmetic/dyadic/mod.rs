//! Dyadic rationals: the unique form, exact ring operations, and ordering,
//! all checked against exact rationals.

mod rounded;

use std::cmp::Ordering;

use cedar_arithmetic::{ArithmeticError, Dyadic, Integer, Rational};

use crate::reference::power_of_two;
use crate::support::{CASES, Generator, integer, rational, run};

fn dyadic(mantissa: i128, exponent: i64) -> Dyadic {
    Dyadic::from_parts(integer(mantissa), exponent).unwrap()
}

#[test]
fn the_form_is_unique() {
    let value = dyadic(12, 3);
    assert_eq!(value.mantissa(), &integer(3));
    assert_eq!(value.exponent(), 5);
    assert_eq!(value, dyadic(3, 5));
    assert_eq!(value, dyadic(48, 1));
    assert_eq!(dyadic(0, 17), Dyadic::ZERO);
    assert_eq!(Dyadic::ZERO.exponent(), 0);
    assert_eq!(dyadic(-1 << 70, -70), dyadic(-1, 0));
    assert_eq!(Dyadic::from_integer(&integer(-40)), dyadic(-5, 3));
    assert_eq!(Dyadic::from_integer(&Integer::ZERO), Dyadic::ZERO);
    assert_eq!(Dyadic::power_of_two(-3), dyadic(1, -3));
}

#[test]
fn exponents_stay_in_the_i64_range() {
    assert_eq!(
        Dyadic::from_parts(integer(2), i64::MAX),
        Err(ArithmeticError::ExponentOutOfRange)
    );
    let largest = Dyadic::power_of_two(i64::MAX);
    assert_eq!(
        largest.add(&largest),
        Err(ArithmeticError::ExponentOutOfRange)
    );
    let smallest = Dyadic::power_of_two(i64::MIN);
    assert_eq!(
        smallest.multiply(&smallest, &run()),
        Err(ArithmeticError::ExponentOutOfRange)
    );
    // Normalizing can bring an exponent back into range.
    assert_eq!(
        Dyadic::from_parts(integer(4), i64::MIN),
        Ok(Dyadic::power_of_two(i64::MIN + 2))
    );
}

#[test]
fn converts_to_exact_rationals() {
    let run = run();
    assert_eq!(dyadic(3, -2).to_rational(), rational(3, 4));
    assert_eq!(dyadic(-5, 2).to_rational(), rational(-20, 1));
    assert_eq!(Dyadic::ZERO.to_rational(), Rational::ZERO);
    assert_eq!(
        Dyadic::power_of_two(-100).to_rational(),
        power_of_two(-100, &run)
    );
}

#[test]
fn exact_operations_agree_with_rationals() {
    let run = run();
    let mut generator = Generator::new(101);
    for _ in 0..CASES {
        let a = generator.dyadic(3, 150);
        let b = generator.dyadic(3, 150);
        let (x, y) = (a.to_rational(), b.to_rational());
        assert_eq!(a.add(&b).unwrap().to_rational(), x.add(&y, &run).unwrap());
        assert_eq!(
            a.subtract(&b).unwrap().to_rational(),
            x.subtract(&y, &run).unwrap()
        );
        assert_eq!(
            a.multiply(&b, &run).unwrap().to_rational(),
            x.multiply(&y, &run).unwrap()
        );
        assert_eq!(a.negate().to_rational(), x.negate());
        assert_eq!(a.abs().to_rational(), x.abs());
        assert_eq!(a.signum(), x.signum());
        assert_eq!(a.is_negative(), x.signum() < 0);
    }
}

#[test]
fn ordering_agrees_with_rationals() {
    let mut generator = Generator::new(102);
    for _ in 0..4 * CASES {
        let a = generator.dyadic(2, 100);
        // Often a near neighbor, so tops and exponents coincide.
        let b = match generator.below(3) {
            0 => a.add(&generator.dyadic(1, 100)).unwrap(),
            1 => a.negate(),
            _ => generator.dyadic(2, 100),
        };
        assert_eq!(
            a.cmp(&b),
            a.to_rational().cmp(&b.to_rational()),
            "{a:?} {b:?}"
        );
        assert_eq!(a.cmp(&a), Ordering::Equal);
    }
}

#[test]
fn ordering_with_far_apart_exponents_is_cheap() {
    // Only same-top values are aligned, so huge exponent gaps cost nothing.
    let huge = Dyadic::power_of_two(1 << 60);
    let tiny = Dyadic::power_of_two(-(1 << 60));
    assert!(tiny < huge);
    assert!(huge.negate() < tiny.negate());
    assert!(tiny.negate() < Dyadic::ZERO);
    let a = dyadic(3, 1 << 40);
    let b = dyadic((3 << 70) + 1, (1 << 40) - 70);
    assert!(a < b);
}
