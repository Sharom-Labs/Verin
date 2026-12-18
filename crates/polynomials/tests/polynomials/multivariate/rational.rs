//! Sparse multivariate polynomials over the rationals.

use verin_arithmetic::Rational;
use verin_polynomials::{Monomial, MonomialOrder, MultivariateRationalPolynomial};

use crate::support::{CASES, Generator, rational, run};

#[test]
fn ring_laws() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(420);
    for _ in 0..CASES / 2 {
        let order = generator.order();
        let a = generator.multivariate_rational(order, 4);
        let b = generator.multivariate_rational(order, 4);
        let c = generator.multivariate_rational(order, 4);
        assert_eq!(a.add(&b, &run).unwrap(), b.add(&a, &run).unwrap());
        assert_eq!(a.subtract(&b, &run).unwrap().add(&b, &run).unwrap(), a);
        let ab = a.multiply(&b, &run).unwrap();
        assert_eq!(ab, a.multiply_schoolbook(&b, &run).unwrap());
        assert_eq!(ab, b.multiply(&a, &run).unwrap());
        assert_eq!(
            a.multiply(&b.add(&c, &run).unwrap(), &run).unwrap(),
            ab.add(&a.multiply(&c, &run).unwrap(), &run).unwrap()
        );
        let point: Vec<Rational> = (0..3)
            .map(|_| rational(generator.below(7) as i64 - 3, 2))
            .collect();
        assert_eq!(
            ab.evaluate(&point, &run).unwrap(),
            a.evaluate(&point, &run)
                .unwrap()
                .multiply(&b.evaluate(&point, &run).unwrap(), &run)
                .unwrap()
        );
        if !b.is_zero() {
            assert_eq!(ab.divide_exact(&b, &run).unwrap(), a);
        }
    }
}

/// f = Σ q_i g_i + r, and no remainder term is divisible by a leading
/// monomial of a divisor.
#[test]
fn division_by_a_list() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(421);
    for _ in 0..CASES / 2 {
        let order = generator.order();
        let f = generator.multivariate_rational(order, 6);
        let divisors = vec![
            generator.multivariate_rational(order, 3),
            generator.multivariate_rational(order, 3),
        ];
        if divisors.iter().any(|d| d.is_zero()) {
            continue;
        }
        let (quotients, remainder) = f.divide_by_list(&divisors, &run).unwrap();
        let mut sum = remainder.clone();
        for (quotient, divisor) in quotients.iter().zip(&divisors) {
            sum = sum
                .add(&quotient.multiply(divisor, &run).unwrap(), &run)
                .unwrap();
        }
        assert_eq!(sum, f);
        for (monomial, _) in remainder.terms() {
            for divisor in &divisors {
                assert!(!divisor.leading_term().unwrap().0.divides(monomial));
            }
        }
    }
}

/// Cox, Little, and O'Shea, section 2.3, example 2: x^2 y + x y^2 + y^2
/// divided by (x y - 1, y^2 - 1) in lex order.
#[test]
fn textbook_division() {
    let _test = verin_test_support::start();
    let run = run();
    let lex = MonomialOrder::Lexicographic;
    let t = |exponents: &[u32], value: i64| (Monomial::new(exponents.to_vec()), rational(value, 1));
    let p = |terms: Vec<(Monomial, Rational)>| {
        MultivariateRationalPolynomial::new(2, lex, terms, &run).unwrap()
    };
    let f = p(vec![t(&[2, 1], 1), t(&[1, 2], 1), t(&[0, 2], 1)]);
    let g1 = p(vec![t(&[1, 1], 1), t(&[0, 0], -1)]);
    let g2 = p(vec![t(&[0, 2], 1), t(&[0, 0], -1)]);
    let (quotients, remainder) = f.divide_by_list(&[g1, g2], &run).unwrap();
    assert_eq!(quotients[0], p(vec![t(&[1, 0], 1), t(&[0, 1], 1)]));
    assert_eq!(quotients[1], p(vec![t(&[0, 0], 1)]));
    assert_eq!(
        remainder,
        p(vec![t(&[1, 0], 1), t(&[0, 1], 1), t(&[0, 0], 1)])
    );
}
