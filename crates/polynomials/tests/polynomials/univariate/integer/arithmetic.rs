//! Ring operations.

use verin_arithmetic::Integer;
use verin_polynomials::IntegerPolynomial;

use crate::support::{CASES, Generator, MANY_CASES, expired_run, integer, polynomial, run};

fn check_ring_laws(a: &IntegerPolynomial, b: &IntegerPolynomial, c: &IntegerPolynomial) {
    let run = run();
    let zero = IntegerPolynomial::zero();
    let one = IntegerPolynomial::constant(Integer::ONE);
    assert_eq!(a.add(b), b.add(a));
    assert_eq!(a.add(b).add(c), a.add(&b.add(c)));
    assert_eq!(a.add(&zero), *a);
    assert_eq!(a.subtract(b).add(b), *a);
    assert_eq!(a.add(&a.negate()), zero);
    let ab = a.multiply(b, &run).unwrap();
    assert_eq!(ab, b.multiply(a, &run).unwrap());
    assert_eq!(
        ab.multiply(c, &run).unwrap(),
        a.multiply(&b.multiply(c, &run).unwrap(), &run).unwrap()
    );
    assert_eq!(
        a.multiply(&b.add(c), &run).unwrap(),
        ab.add(&a.multiply(c, &run).unwrap())
    );
    assert_eq!(a.multiply(&one, &run).unwrap(), *a);
    assert_eq!(a.multiply(&zero, &run).unwrap(), zero);
    if let (Some(left), Some(right)) = (a.degree(), b.degree()) {
        assert_eq!(ab.degree(), Some(left + right));
    }
}

#[test]
fn ring_laws_on_random_polynomials() {
    let _test = verin_test_support::start();
    let mut generator = Generator::new(100);
    for _ in 0..CASES {
        let a = generator.polynomial(5, 2);
        let b = generator.polynomial(5, 2);
        let c = generator.polynomial(5, 2);
        check_ring_laws(&a, &b, &c);
    }
}

#[test]
fn known_products() {
    let _test = verin_test_support::start();
    let run = run();
    // (x + 1)(x - 1) = x^2 - 1
    assert_eq!(
        polynomial(&[1, 1])
            .multiply(&polynomial(&[-1, 1]), &run)
            .unwrap(),
        polynomial(&[-1, 0, 1])
    );
    assert_eq!(
        polynomial(&[1, 1]).power(3, &run).unwrap(),
        polynomial(&[1, 3, 3, 1])
    );
    assert_eq!(polynomial(&[5]).power(0, &run).unwrap(), polynomial(&[1]));
    assert_eq!(polynomial(&[1, 2]).shift(2), polynomial(&[0, 0, 1, 2]));
    assert_eq!(
        polynomial(&[1, -2]).scale(&integer(-3), &run).unwrap(),
        polynomial(&[-3, 6])
    );
}

/// Kronecker substitution (used from 16 coefficients) agrees with the
/// schoolbook method, including all-negative and carry-heavy coefficients.
#[test]
fn kronecker_matches_schoolbook() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(101);
    for case in 0..4 {
        let length = 16 + generator.below(4) as usize;
        let mut a = generator.polynomial(length, 1);
        let mut b = generator.polynomial(length, 2);
        if case == 0 {
            let negative = Integer::from_sign_and_limbs(true, vec![u64::MAX, u64::MAX]);
            a = IntegerPolynomial::new(vec![negative.clone(); 17]);
            b = IntegerPolynomial::new(vec![negative; 17]);
        }
        if case == 1 {
            let one = Integer::ONE;
            let minus = integer(-1);
            let mut coefficients = Vec::new();
            for index in 0..20 {
                coefficients.push(if index % 3 == 0 {
                    minus.clone()
                } else {
                    one.clone()
                });
            }
            a = IntegerPolynomial::new(coefficients.clone());
            b = IntegerPolynomial::new(coefficients);
        }
        assert_eq!(
            a.multiply(&b, &run).unwrap(),
            a.multiply_schoolbook(&b, &run).unwrap()
        );
    }
}

#[test]
fn stops_when_the_run_expires() {
    let _test = verin_test_support::start();
    let p = IntegerPolynomial::new(vec![integer(3); 40]);
    assert!(p.multiply(&p, &expired_run()).is_err());
    assert!(p.multiply_schoolbook(&p, &expired_run()).is_err());
}

#[test]
#[ignore = "slow: ring laws and Kronecker agreement on larger polynomials"]
fn sweep_ring_laws() {
    let run = run();
    let mut generator = Generator::new(102);
    for _ in 0..MANY_CASES / 10 {
        let a = generator.polynomial(40, 4);
        let b = generator.polynomial(40, 4);
        let c = generator.polynomial(40, 4);
        check_ring_laws(&a, &b, &c);
        assert_eq!(
            a.multiply(&b, &run).unwrap(),
            a.multiply_schoolbook(&b, &run).unwrap()
        );
    }
}
