//! Ring operations, evaluation, and differentiation.

use verin_number_theory::Modulus;
use verin_polynomials::{ModularPolynomial, PolynomialError};

use crate::support::{CASES, Generator, LARGE_PRIME, SMALL_PRIME, expired_run, modulus, run};

fn moduli() -> [Modulus; 4] {
    [
        modulus(SMALL_PRIME),
        modulus(LARGE_PRIME),
        modulus(u64::MAX),
        modulus(12),
    ]
}

/// The product computed term by term with a reduction after every step.
fn naive_product(a: &ModularPolynomial, b: &ModularPolynomial) -> ModularPolynomial {
    let m = a.modulus();
    if a.is_zero() || b.is_zero() {
        return ModularPolynomial::zero(m);
    }
    let mut result = vec![0; a.coefficients().len() + b.coefficients().len() - 1];
    for (i, x) in a.coefficients().iter().enumerate() {
        for (j, y) in b.coefficients().iter().enumerate() {
            result[i + j] = m.add(result[i + j], m.multiply(*x, *y));
        }
    }
    ModularPolynomial::new(m, result)
}

#[test]
fn ring_laws() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(210);
    for _ in 0..CASES {
        for m in moduli() {
            let a = generator.modular_polynomial(m, 6);
            let b = generator.modular_polynomial(m, 6);
            let c = generator.modular_polynomial(m, 6);
            let zero = ModularPolynomial::zero(m);
            assert_eq!(a.add(&b).unwrap(), b.add(&a).unwrap());
            assert_eq!(a.subtract(&b).unwrap().add(&b).unwrap(), a);
            assert_eq!(a.add(&a.negate()).unwrap(), zero);
            let ab = a.multiply(&b, &run).unwrap();
            assert_eq!(ab, naive_product(&a, &b));
            assert_eq!(ab, b.multiply(&a, &run).unwrap());
            assert_eq!(
                a.multiply(&b.add(&c).unwrap(), &run).unwrap(),
                ab.add(&a.multiply(&c, &run).unwrap()).unwrap()
            );
            let point = generator.next_u64();
            assert_eq!(
                ab.evaluate(point),
                m.multiply(a.evaluate(point), b.evaluate(point))
            );
            let product_rule = a
                .derivative()
                .multiply(&b, &run)
                .unwrap()
                .add(&a.multiply(&b.derivative(), &run).unwrap())
                .unwrap();
            assert_eq!(ab.derivative(), product_rule);
        }
    }
}

/// Long products accumulate many 126-bit terms before reducing.
#[test]
fn long_products_near_the_word_size() {
    let _test = verin_test_support::start();
    let run = run();
    let m = modulus(u64::MAX);
    let a = ModularPolynomial::new(m, vec![u64::MAX - 1; 40]);
    assert_eq!(a.multiply(&a, &run).unwrap(), naive_product(&a, &a));
}

#[test]
fn scaling_shifting_and_characteristic() {
    let _test = verin_test_support::start();
    let five = modulus(5);
    let p = ModularPolynomial::new(five, vec![1, 2, 3]);
    assert_eq!(p.scale(2).coefficients(), [2, 4, 1]);
    assert_eq!(p.scale(5), ModularPolynomial::zero(five));
    assert_eq!(p.shift(1).coefficients(), [0, 1, 2, 3]);
    // d/dx x^5 = 5 x^4 = 0 in characteristic 5.
    assert!(
        ModularPolynomial::variable(five)
            .shift(4)
            .derivative()
            .is_zero()
    );
}

#[test]
fn mixing_moduli_is_an_error() {
    let _test = verin_test_support::start();
    let a = ModularPolynomial::constant(modulus(7), 1);
    let b = ModularPolynomial::constant(modulus(11), 1);
    assert_eq!(a.add(&b), Err(PolynomialError::DifferentModuli));
    assert_eq!(
        a.multiply(&b, &run()),
        Err(PolynomialError::DifferentModuli)
    );
    assert_eq!(a.gcd(&b, &run()), Err(PolynomialError::DifferentModuli));
}

#[test]
fn stops_when_the_run_expires() {
    let _test = verin_test_support::start();
    let a = ModularPolynomial::new(modulus(7), vec![1; 20]);
    assert!(matches!(
        a.multiply(&a, &expired_run()),
        Err(PolynomialError::Interrupted(_))
    ));
}
