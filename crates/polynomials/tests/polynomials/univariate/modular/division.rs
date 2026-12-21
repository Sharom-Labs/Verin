//! Division with remainder.

use verin_polynomials::{ModularPolynomial, PolynomialError};

use crate::support::{CASES, Generator, LARGE_PRIME, SMALL_PRIME, modulus, run};

#[test]
fn division_identity_modulo_primes() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(220);
    for _ in 0..CASES {
        for m in [modulus(SMALL_PRIME), modulus(LARGE_PRIME)] {
            let a = generator.modular_polynomial(m, 8);
            let b = generator.modular_polynomial(m, 4);
            assert_division_identity(&a, &b, &run);
        }
    }
}

#[test]
fn dense_division_identity_modulo_small_primes() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(223);
    for p in [11, 61] {
        let m = modulus(p);
        for _ in 0..3 {
            let a = generator.modular_polynomial(m, 192);
            let b = generator.modular_polynomial(m, 65);
            assert_division_identity(&a, &b, &run);
        }
    }
}

fn assert_division_identity(
    a: &ModularPolynomial,
    b: &ModularPolynomial,
    run: &verin_execution::Run,
) {
    if b.is_zero() {
        assert_eq!(
            a.divide_with_remainder(b, run),
            Err(PolynomialError::DivisionByZero)
        );
        return;
    }
    let (quotient, remainder) = a.divide_with_remainder(b, run).unwrap();
    assert_eq!(
        quotient.multiply(b, run).unwrap().add(&remainder).unwrap(),
        *a
    );
    assert!(remainder.degree() < b.degree());
    let product = a.multiply(b, run).unwrap();
    assert_eq!(product.divide_exact(b, run).unwrap(), *a);
}

#[test]
fn composite_moduli_need_invertible_leading_coefficients() {
    let _test = verin_test_support::start();
    let run = run();
    let six = modulus(6);
    let a = ModularPolynomial::new(six, vec![1, 0, 1]);
    let not_unit = ModularPolynomial::new(six, vec![1, 2]);
    let unit = ModularPolynomial::new(six, vec![2, 5]);
    assert_eq!(
        a.divide_with_remainder(&not_unit, &run),
        Err(PolynomialError::NotInvertible)
    );
    let (quotient, remainder) = a.divide_with_remainder(&unit, &run).unwrap();
    assert_eq!(
        quotient
            .multiply(&unit, &run)
            .unwrap()
            .add(&remainder)
            .unwrap(),
        a
    );
    assert_eq!(not_unit.make_monic(), Err(PolynomialError::NotInvertible));
    assert_eq!(
        a.divide_exact(&ModularPolynomial::new(six, vec![0, 1]), &run),
        Err(PolynomialError::NotDivisible)
    );
}

#[test]
fn monic_associates() {
    let _test = verin_test_support::start();
    let seven = modulus(7);
    let p = ModularPolynomial::new(seven, vec![1, 2, 3]);
    let monic = p.make_monic().unwrap();
    assert_eq!(monic.leading_coefficient(), 1);
    assert_eq!(monic.scale(3), p);
}
