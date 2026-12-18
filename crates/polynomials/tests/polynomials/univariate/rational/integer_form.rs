//! Content and primitive part, gcd, and square-free decomposition.

use verin_arithmetic::Rational;
use verin_polynomials::{IntegerPolynomial, RationalPolynomial};

use crate::support::{CASES, Generator, polynomial, rational, rational_polynomial, run};

#[test]
fn content_and_primitive_part() {
    let _test = verin_test_support::start();
    let run = run();
    let p = rational_polynomial(&[(-1, 2), (1, 3)]);
    let (content, primitive) = p.content_and_primitive_part(&run).unwrap();
    assert_eq!(content, rational(1, 6));
    assert_eq!(primitive, polynomial(&[-3, 2]));
    let mut generator = Generator::new(320);
    for _ in 0..CASES {
        let p = generator.rational_polynomial(5);
        let (content, primitive) = p.content_and_primitive_part(&run).unwrap();
        let back = RationalPolynomial::from_integer_polynomial(&primitive)
            .scale(&content, &run)
            .unwrap();
        assert_eq!(back, p);
        if !p.is_zero() {
            assert!(content.signum() > 0);
            assert_eq!(
                primitive.content(&run).unwrap(),
                verin_arithmetic::Integer::ONE
            );
        }
    }
    assert_eq!(
        RationalPolynomial::zero()
            .content_and_primitive_part(&run)
            .unwrap(),
        (Rational::ZERO, IntegerPolynomial::zero())
    );
}

#[test]
fn gcds_are_monic_and_multiply_back() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(321);
    for _ in 0..CASES / 2 {
        let common = generator.rational_polynomial(3);
        let a = generator
            .rational_polynomial(4)
            .multiply(&common, &run)
            .unwrap();
        let b = generator
            .rational_polynomial(4)
            .multiply(&common, &run)
            .unwrap();
        let (g, left, right) = a.gcd(&b, &run).unwrap();
        assert_eq!(g.multiply(&left, &run).unwrap(), a);
        assert_eq!(g.multiply(&right, &run).unwrap(), b);
        if a.is_zero() && b.is_zero() {
            assert!(g.is_zero());
            continue;
        }
        assert_eq!(g.leading_coefficient(), Rational::ONE);
        assert_eq!(
            left.gcd(&right, &run).unwrap().0,
            RationalPolynomial::constant(Rational::ONE)
        );
        if !common.is_zero() {
            assert!(g.divide_exact(&common, &run).is_ok());
        }
    }
}

#[test]
fn square_free_decomposition() {
    let _test = verin_test_support::start();
    let run = run();
    // (3/2) (x - 1/2)^2 (x + 1)
    let factor = rational_polynomial(&[(-1, 2), (1, 1)]);
    let p = factor
        .multiply(&factor, &run)
        .unwrap()
        .multiply(&rational_polynomial(&[(1, 1), (1, 1)]), &run)
        .unwrap()
        .scale(&rational(3, 2), &run)
        .unwrap();
    let (leading, factors) = p.square_free_decomposition(&run).unwrap();
    assert_eq!(leading, rational(3, 2));
    assert_eq!(
        factors,
        vec![(rational_polynomial(&[(1, 1), (1, 1)]), 1), (factor, 2)]
    );
    assert_eq!(
        RationalPolynomial::zero()
            .square_free_decomposition(&run)
            .unwrap(),
        (Rational::ZERO, vec![])
    );
}
