//! Evaluation and differentiation.

use verin_polynomials::IntegerPolynomial;

use crate::support::{CASES, Generator, integer, polynomial, run};

#[test]
fn evaluation_is_a_ring_homomorphism() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(120);
    for _ in 0..CASES {
        let a = generator.polynomial(6, 2);
        let b = generator.polynomial(6, 2);
        let point = generator.coefficient(1);
        let at = |p: &IntegerPolynomial| p.evaluate(&point, &run).unwrap();
        assert_eq!(at(&a.add(&b)), at(&a).add(&at(&b)));
        assert_eq!(
            at(&a.multiply(&b, &run).unwrap()),
            at(&a).multiply(&at(&b), &run).unwrap()
        );
    }
    assert_eq!(
        polynomial(&[1, 2, 3]).evaluate(&integer(10), &run).unwrap(),
        integer(321)
    );
}

#[test]
fn derivative_follows_the_product_rule() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(121);
    for _ in 0..CASES {
        let a = generator.polynomial(6, 2);
        let b = generator.polynomial(6, 2);
        let product = a.multiply(&b, &run).unwrap();
        let expected = a
            .derivative(&run)
            .unwrap()
            .multiply(&b, &run)
            .unwrap()
            .add(&a.multiply(&b.derivative(&run).unwrap(), &run).unwrap());
        assert_eq!(product.derivative(&run).unwrap(), expected);
    }
    assert_eq!(
        polynomial(&[5, 3, 0, 2]).derivative(&run).unwrap(),
        polynomial(&[3, 0, 6])
    );
    assert_eq!(
        polynomial(&[5]).derivative(&run).unwrap(),
        IntegerPolynomial::zero()
    );
}
