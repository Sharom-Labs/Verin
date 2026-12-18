//! Polynomials over the integers.

mod arithmetic;
mod content;
mod division;
mod evaluation;
mod gcd;
mod square_free;

use verin_arithmetic::Integer;
use verin_polynomials::IntegerPolynomial;

use crate::support::{hash_of, integer, polynomial};

#[test]
fn normal_form_drops_trailing_zeros() {
    let _test = verin_test_support::start();
    let padded = IntegerPolynomial::new(vec![integer(1), integer(2), Integer::ZERO, Integer::ZERO]);
    let plain = polynomial(&[1, 2]);
    assert_eq!(padded, plain);
    assert_eq!(hash_of(&padded), hash_of(&plain));
    assert_eq!(padded.coefficients().len(), 2);
    assert_eq!(padded.degree(), Some(1));
    assert_eq!(polynomial(&[0, 0]), IntegerPolynomial::zero());
    assert_eq!(IntegerPolynomial::zero().degree(), None);
    assert!(IntegerPolynomial::zero().is_zero());
    assert_eq!(
        IntegerPolynomial::zero().leading_coefficient(),
        Integer::ZERO
    );
}

#[test]
fn accessors() {
    let _test = verin_test_support::start();
    let p = polynomial(&[3, 0, -5]);
    assert_eq!(p.coefficient(0), integer(3));
    assert_eq!(p.coefficient(2), integer(-5));
    assert_eq!(p.coefficient(7), Integer::ZERO);
    assert_eq!(p.leading_coefficient(), integer(-5));
    assert_eq!(IntegerPolynomial::variable(), polynomial(&[0, 1]));
    assert_eq!(IntegerPolynomial::constant(integer(4)), polynomial(&[4]));
    assert_eq!(
        IntegerPolynomial::constant(Integer::ZERO),
        IntegerPolynomial::zero()
    );
}
