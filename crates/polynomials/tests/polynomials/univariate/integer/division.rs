//! Division.

use verin_arithmetic::Integer;
use verin_polynomials::{IntegerPolynomial, PolynomialError};

use crate::support::{CASES, Generator, polynomial, run};

#[test]
fn product_divided_by_a_factor_is_the_other_factor() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(110);
    for _ in 0..CASES {
        let a = generator.polynomial(6, 2);
        let b = generator.polynomial(6, 2);
        if b.is_zero() {
            continue;
        }
        let product = a.multiply(&b, &run).unwrap();
        assert_eq!(product.divide_exact(&b, &run).unwrap(), a);
    }
}

#[test]
fn division_identity_for_monic_divisors() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(111);
    for _ in 0..CASES {
        let a = generator.polynomial(8, 2);
        let mut divisor = generator.small_polynomial(4, 5);
        let degree = divisor.degree().map_or(0, |d| d + 1);
        divisor = divisor.add(&polynomial(&[1]).shift(degree));
        if generator.coin() {
            divisor = divisor.negate();
        }
        let (quotient, remainder) = a.divide_with_remainder(&divisor, &run).unwrap();
        assert_eq!(
            quotient.multiply(&divisor, &run).unwrap().add(&remainder),
            a
        );
        assert!(remainder.degree() < divisor.degree());
    }
}

#[test]
fn pseudo_division_identity() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(112);
    for _ in 0..CASES {
        let a = generator.polynomial(7, 1);
        let degree = 1 + generator.below(3) as usize;
        let b = generator.small_polynomial_of_degree(degree, 9);
        let (quotient, remainder) = a.pseudo_divide(&b, &run).unwrap();
        let exponent = match a.degree() {
            Some(degree) if degree >= b.degree().unwrap() => {
                (degree - b.degree().unwrap() + 1) as u32
            }
            _ => 0,
        };
        let multiplier = b.leading_coefficient().power(exponent, &run).unwrap();
        assert_eq!(
            a.scale(&multiplier, &run).unwrap(),
            quotient.multiply(&b, &run).unwrap().add(&remainder)
        );
        assert!(remainder.degree() < b.degree());
    }
}

#[test]
fn inexact_and_zero_divisions_are_errors() {
    let _test = verin_test_support::start();
    let run = run();
    let x_squared_plus_one = polynomial(&[1, 0, 1]);
    let two_x = polynomial(&[0, 2]);
    assert_eq!(
        x_squared_plus_one.divide_with_remainder(&two_x, &run),
        Err(PolynomialError::NotDivisible)
    );
    assert_eq!(
        x_squared_plus_one.divide_exact(&polynomial(&[1, 1]), &run),
        Err(PolynomialError::NotDivisible)
    );
    assert_eq!(
        polynomial(&[1]).divide_exact(&polynomial(&[0, 1]), &run),
        Err(PolynomialError::NotDivisible)
    );
    assert_eq!(
        x_squared_plus_one.divide_exact(&IntegerPolynomial::zero(), &run),
        Err(PolynomialError::DivisionByZero)
    );
    assert_eq!(
        x_squared_plus_one.pseudo_divide(&IntegerPolynomial::zero(), &run),
        Err(PolynomialError::DivisionByZero)
    );
    // (2x^2 + 2) / 2 is exact.
    assert_eq!(
        polynomial(&[2, 0, 2])
            .divide_exact(&IntegerPolynomial::constant(Integer::from_i64(2)), &run)
            .unwrap(),
        x_squared_plus_one
    );
    assert_eq!(
        IntegerPolynomial::zero()
            .divide_exact(&two_x, &run)
            .unwrap(),
        IntegerPolynomial::zero()
    );
}
