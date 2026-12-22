//! Greatest common divisors with cofactors, and Bézout coefficients.

use verin_polynomials::{ModularPolynomial, PolynomialError};

use crate::support::{CASES, Generator, LARGE_PRIME, SMALL_PRIME, modulus, run};

#[test]
fn cofactors_multiply_back_and_are_coprime() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(230);
    for _ in 0..CASES {
        for m in [modulus(SMALL_PRIME), modulus(LARGE_PRIME)] {
            let common = generator.modular_polynomial(m, 3);
            let a = generator
                .modular_polynomial(m, 5)
                .multiply(&common, &run)
                .unwrap();
            let b = generator
                .modular_polynomial(m, 5)
                .multiply(&common, &run)
                .unwrap();
            let (g, left, right) = a.gcd(&b, &run).unwrap();
            assert_eq!(g.multiply(&left, &run).unwrap(), a);
            assert_eq!(g.multiply(&right, &run).unwrap(), b);
            if a.is_zero() && b.is_zero() {
                assert!(g.is_zero());
                continue;
            }
            assert_eq!(g.leading_coefficient(), 1);
            assert_eq!(
                left.gcd(&right, &run).unwrap().0,
                ModularPolynomial::constant(m, 1)
            );
            if !common.is_zero() {
                assert!(g.divide_exact(&common, &run).is_ok());
            }
        }
    }
}

#[test]
#[ignore = "slow: long Euclidean chains over several prime fields"]
fn dense_gcd_recovers_a_planted_divisor_across_degree_drops() {
    let run = run();
    let mut random = Generator::new(34436);
    for m in [
        modulus(SMALL_PRIME),
        modulus(LARGE_PRIME),
        modulus(23),
        modulus(65_537),
    ] {
        let (mut a, mut b) = (
            ModularPolynomial::constant(m, 1),
            ModularPolynomial::zero(m),
        );
        // The construction is unimodular, so the two cofactors are
        // provably coprime regardless of the chosen quotients.
        for i in 0..248 {
            let degree = [1, 3, 22][i % 3];
            let mut q = random
                .modular_polynomial(m, degree)
                .add(&ModularPolynomial::variable(m).shift(degree))
                .unwrap();
            if m.value() == 65_537 && degree == 22 {
                // Consecutive residues straddle the signed boundary.
                let mut coefficients = q.coefficients().to_vec();
                coefficients[0] = 32_768;
                coefficients[1] = 32_769;
                q = ModularPolynomial::new(m, coefficients);
            }
            let c = q.multiply(&a, &run).unwrap().add(&b).unwrap();
            (a, b) = (c, a);
        }
        let common = random.modular_polynomial(m, 187).make_monic().unwrap();
        let p = a.multiply(&common, &run).unwrap();
        let q = b.multiply(&common, &run).unwrap();
        assert_eq!(p.gcd(&q, &run).unwrap(), (common, a, b));
    }
}

#[test]
fn bezout_coefficients() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(231);
    for _ in 0..CASES {
        let m = modulus(SMALL_PRIME);
        let a = generator.modular_polynomial(m, 6);
        let b = generator.modular_polynomial(m, 6);
        let (g, s, t) = a.extended_gcd(&b, &run).unwrap();
        assert_eq!(g, a.gcd(&b, &run).unwrap().0);
        let combination = s
            .multiply(&a, &run)
            .unwrap()
            .add(&t.multiply(&b, &run).unwrap())
            .unwrap();
        assert_eq!(combination, g);
    }
}

#[test]
fn composite_moduli_can_fail() {
    let _test = verin_test_support::start();
    let run = run();
    let four = modulus(4);
    let a = ModularPolynomial::new(four, vec![1, 0, 1]);
    let b = ModularPolynomial::new(four, vec![1, 2]);
    assert_eq!(a.gcd(&b, &run), Err(PolynomialError::NotInvertible));
}
