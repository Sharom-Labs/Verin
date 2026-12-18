//! Division with remainder over a field.

use verin_polynomials::{PolynomialError, RationalPolynomial};

use crate::support::{CASES, Generator, rational, rational_polynomial, run};

#[test]
fn division_identity() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(310);
    for _ in 0..CASES {
        let a = generator.rational_polynomial(6);
        let b = generator.rational_polynomial(3);
        if b.is_zero() {
            assert_eq!(
                a.divide_with_remainder(&b, &run),
                Err(PolynomialError::DivisionByZero)
            );
            continue;
        }
        let (quotient, remainder) = a.divide_with_remainder(&b, &run).unwrap();
        assert_eq!(
            quotient
                .multiply(&b, &run)
                .unwrap()
                .add(&remainder, &run)
                .unwrap(),
            a
        );
        assert!(remainder.degree() < b.degree());
        let product = a.multiply(&b, &run).unwrap();
        assert_eq!(product.divide_exact(&b, &run).unwrap(), a);
    }
}

#[test]
fn inexact_division_and_monic_associates() {
    let _test = verin_test_support::start();
    let run = run();
    let a = rational_polynomial(&[(1, 1), (0, 1), (1, 1)]);
    assert_eq!(
        a.divide_exact(&rational_polynomial(&[(1, 1), (1, 1)]), &run),
        Err(PolynomialError::NotDivisible)
    );
    let p = rational_polynomial(&[(1, 1), (3, 2)]);
    let monic = p.make_monic(&run).unwrap();
    assert_eq!(monic, rational_polynomial(&[(2, 3), (1, 1)]));
    assert_eq!(monic.scale(&rational(3, 2), &run).unwrap(), p);
    assert_eq!(
        RationalPolynomial::zero().make_monic(&run).unwrap(),
        RationalPolynomial::zero()
    );
}
