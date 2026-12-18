//! Ring operations, evaluation, and differentiation.

use verin_arithmetic::Rational;
use verin_polynomials::RationalPolynomial;

use crate::support::{CASES, Generator, expired_run, rational, rational_polynomial, run};

#[test]
fn ring_laws() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(300);
    for _ in 0..CASES / 2 {
        let a = generator.rational_polynomial(4);
        let b = generator.rational_polynomial(4);
        let c = generator.rational_polynomial(4);
        assert_eq!(a.add(&b, &run).unwrap(), b.add(&a, &run).unwrap());
        assert_eq!(a.subtract(&b, &run).unwrap().add(&b, &run).unwrap(), a);
        assert!(a.add(&a.negate(), &run).unwrap().is_zero());
        let ab = a.multiply(&b, &run).unwrap();
        assert_eq!(ab, b.multiply(&a, &run).unwrap());
        assert_eq!(
            a.multiply(&b.add(&c, &run).unwrap(), &run).unwrap(),
            ab.add(&a.multiply(&c, &run).unwrap(), &run).unwrap()
        );
        let point = rational(generator.below(9) as i64 - 4, 3);
        assert_eq!(
            ab.evaluate(&point, &run).unwrap(),
            a.evaluate(&point, &run)
                .unwrap()
                .multiply(&b.evaluate(&point, &run).unwrap(), &run)
                .unwrap()
        );
        let product_rule = a
            .derivative(&run)
            .unwrap()
            .multiply(&b, &run)
            .unwrap()
            .add(
                &a.multiply(&b.derivative(&run).unwrap(), &run).unwrap(),
                &run,
            )
            .unwrap();
        assert_eq!(ab.derivative(&run).unwrap(), product_rule);
    }
}

#[test]
fn known_values() {
    let _test = verin_test_support::start();
    let run = run();
    let half_x_plus_one = rational_polynomial(&[(1, 1), (1, 2)]);
    assert_eq!(
        half_x_plus_one.multiply(&half_x_plus_one, &run).unwrap(),
        rational_polynomial(&[(1, 1), (1, 1), (1, 4)])
    );
    assert_eq!(
        half_x_plus_one.scale(&rational(2, 1), &run).unwrap(),
        rational_polynomial(&[(2, 1), (1, 1)])
    );
    assert!(
        half_x_plus_one
            .scale(&Rational::ZERO, &run)
            .unwrap()
            .is_zero()
    );
    assert!(
        RationalPolynomial::zero()
            .multiply(&half_x_plus_one, &run)
            .unwrap()
            .is_zero()
    );
}

#[test]
fn stops_when_the_run_expires() {
    let _test = verin_test_support::start();
    let p = rational_polynomial(&[(1, 2), (1, 3)]);
    assert!(p.multiply(&p, &expired_run()).is_err());
}
