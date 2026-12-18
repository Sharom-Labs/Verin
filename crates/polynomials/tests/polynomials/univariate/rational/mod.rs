//! Polynomials over the rationals.

mod arithmetic;
mod division;
mod integer_form;

use verin_arithmetic::Rational;
use verin_polynomials::RationalPolynomial;

use crate::support::{hash_of, polynomial, rational, rational_polynomial};

#[test]
fn normal_form_and_accessors() {
    let _test = verin_test_support::start();
    let p = RationalPolynomial::new(vec![rational(1, 2), rational(2, 4), Rational::ZERO]);
    assert_eq!(p, rational_polynomial(&[(1, 2), (1, 2)]));
    assert_eq!(
        hash_of(&p),
        hash_of(&rational_polynomial(&[(2, 4), (3, 6)]))
    );
    assert_eq!(p.degree(), Some(1));
    assert_eq!(p.leading_coefficient(), rational(1, 2));
    assert_eq!(p.coefficient(5), Rational::ZERO);
    assert!(!p.has_integer_coefficients());
    let integral = RationalPolynomial::from_integer_polynomial(&polynomial(&[1, -2]));
    assert!(integral.has_integer_coefficients());
    assert_eq!(RationalPolynomial::variable().degree(), Some(1));
    assert_eq!(RationalPolynomial::zero().degree(), None);
}
