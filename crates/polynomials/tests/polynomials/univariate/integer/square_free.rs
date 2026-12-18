//! Square-free decomposition.

use verin_arithmetic::Integer;
use verin_polynomials::IntegerPolynomial;

use crate::support::{CASES, Generator, integer, polynomial, run};

/// Multiplies back, and each factor is primitive, square-free, of positive
/// degree with a positive leading coefficient, the factors pairwise coprime.
fn check_decomposition(p: &IntegerPolynomial) {
    let run = run();
    let (content, factors) = p.square_free_decomposition(&run).unwrap();
    let mut product = IntegerPolynomial::constant(content);
    let one = IntegerPolynomial::constant(Integer::ONE);
    for (index, (factor, multiplicity)) in factors.iter().enumerate() {
        assert!(factor.degree().unwrap() > 0);
        assert!(factor.leading_coefficient().signum() > 0);
        assert_eq!(factor.content(&run).unwrap(), Integer::ONE);
        let derivative = factor.derivative(&run).unwrap();
        assert_eq!(factor.gcd(&derivative, &run).unwrap().0, one);
        for (other, _) in &factors[index + 1..] {
            assert_eq!(factor.gcd(other, &run).unwrap().0, one);
        }
        if index > 0 {
            assert!(*multiplicity > factors[index - 1].1);
        }
        product = product
            .multiply(&factor.power(*multiplicity as u32, &run).unwrap(), &run)
            .unwrap();
    }
    assert_eq!(product, *p);
}

#[test]
fn known_decompositions() {
    let _test = verin_test_support::start();
    let run = run();
    // -2 (x + 1) (x - 1)^2 x^3
    let p = polynomial(&[-2])
        .multiply(&polynomial(&[1, 1]), &run)
        .unwrap()
        .multiply(&polynomial(&[-1, 1]).power(2, &run).unwrap(), &run)
        .unwrap()
        .multiply(&polynomial(&[0, 1]).power(3, &run).unwrap(), &run)
        .unwrap();
    let (content, factors) = p.square_free_decomposition(&run).unwrap();
    assert_eq!(content, integer(-2));
    assert_eq!(
        factors,
        vec![
            (polynomial(&[1, 1]), 1),
            (polynomial(&[-1, 1]), 2),
            (polynomial(&[0, 1]), 3)
        ]
    );
    assert_eq!(
        p.square_free_part(&run).unwrap(),
        polynomial(&[0, -1, 0, 1])
    );
    assert_eq!(
        IntegerPolynomial::zero()
            .square_free_decomposition(&run)
            .unwrap(),
        (Integer::ZERO, vec![])
    );
    assert_eq!(
        polynomial(&[-7]).square_free_decomposition(&run).unwrap(),
        (integer(-7), vec![])
    );
}

#[test]
fn random_products_of_powers() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(150);
    for _ in 0..CASES / 3 {
        let mut p = IntegerPolynomial::constant(generator.coefficient(1));
        for multiplicity in 1..=3 {
            let factor = generator.small_polynomial(3, 5);
            if !factor.is_zero() {
                p = p
                    .multiply(&factor.power(multiplicity, &run).unwrap(), &run)
                    .unwrap();
            }
        }
        check_decomposition(&p);
    }
}
