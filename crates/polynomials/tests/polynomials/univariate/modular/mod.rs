//! Polynomials over the integers modulo m.

mod arithmetic;
mod division;
mod gcd;

use verin_polynomials::ModularPolynomial;

use crate::support::{Generator, LARGE_PRIME, hash_of, modulus, polynomial};

#[test]
fn normal_form_reduces_and_drops_trailing_zeros() {
    let _test = verin_test_support::start();
    let seven = modulus(7);
    let p = ModularPolynomial::new(seven, vec![8, 14, 21]);
    assert_eq!(p, ModularPolynomial::new(seven, vec![1]));
    assert_eq!(hash_of(&p), hash_of(&ModularPolynomial::constant(seven, 1)));
    assert_eq!(p.degree(), Some(0));
    assert!(ModularPolynomial::new(seven, vec![7]).is_zero());
    assert_eq!(ModularPolynomial::zero(seven).degree(), None);
    assert_eq!(ModularPolynomial::variable(seven).coefficients(), [0, 1]);
    // Different moduli never compare equal.
    assert_ne!(
        ModularPolynomial::constant(seven, 1),
        ModularPolynomial::constant(modulus(11), 1)
    );
}

#[test]
fn integer_images_and_symmetric_lifts() {
    let _test = verin_test_support::start();
    let seven = modulus(7);
    let p = polynomial(&[-1, 3, -10]);
    let image = ModularPolynomial::from_integer_polynomial(&p, seven);
    assert_eq!(image.coefficients(), [6, 3, 4]);
    assert_eq!(
        image.to_symmetric_integer_polynomial(),
        polynomial(&[-1, 3, -3])
    );
    let mut generator = Generator::new(200);
    let large = modulus(LARGE_PRIME);
    for _ in 0..8 {
        let small = generator.small_polynomial(6, 1_000_000);
        let image = ModularPolynomial::from_integer_polynomial(&small, large);
        assert_eq!(image.to_symmetric_integer_polynomial(), small);
    }
}
