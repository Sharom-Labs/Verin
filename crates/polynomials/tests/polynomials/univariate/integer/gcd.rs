//! Greatest common divisors with cofactors.

use verin_arithmetic::Integer;
use verin_polynomials::IntegerPolynomial;

use crate::support::{CASES, Generator, MANY_CASES, expired_run, polynomial, run};

/// g divides both (the cofactors multiply back), has a positive leading
/// coefficient, and the cofactors are coprime: that characterizes the gcd.
fn check_gcd(a: &IntegerPolynomial, b: &IntegerPolynomial) -> IntegerPolynomial {
    let run = run();
    let (g, left, right) = a.gcd(b, &run).unwrap();
    assert_eq!(g.multiply(&left, &run).unwrap(), *a);
    assert_eq!(g.multiply(&right, &run).unwrap(), *b);
    if a.is_zero() && b.is_zero() {
        assert!(g.is_zero());
        return g;
    }
    assert!(g.leading_coefficient().signum() > 0);
    let (cofactor_gcd, _, _) = left.gcd(&right, &run).unwrap();
    assert_eq!(cofactor_gcd, IntegerPolynomial::constant(Integer::ONE));
    g
}

#[test]
fn known_gcds() {
    let _test = verin_test_support::start();
    let run = run();
    // gcd(x^2 - 1, x^2 + 2x + 1) = x + 1
    let (g, left, right) = polynomial(&[-1, 0, 1])
        .gcd(&polynomial(&[1, 2, 1]), &run)
        .unwrap();
    assert_eq!(g, polynomial(&[1, 1]));
    assert_eq!(left, polynomial(&[-1, 1]));
    assert_eq!(right, polynomial(&[1, 1]));
    // Contents: gcd(6x + 6, 4x - 4) = 2.
    assert_eq!(
        polynomial(&[6, 6])
            .gcd(&polynomial(&[-4, 4]), &run)
            .unwrap()
            .0,
        polynomial(&[2])
    );
    // Signs: gcd(-x, 0) = x with cofactor -1.
    let (g, left, right) = polynomial(&[0, -1])
        .gcd(&IntegerPolynomial::zero(), &run)
        .unwrap();
    assert_eq!(
        (g, left, right),
        (
            polynomial(&[0, 1]),
            polynomial(&[-1]),
            IntegerPolynomial::zero()
        )
    );
    check_gcd(&IntegerPolynomial::zero(), &IntegerPolynomial::zero());
    check_gcd(&polynomial(&[3]), &polynomial(&[0, 5]));
}

#[test]
fn common_factors_are_found() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(140);
    for _ in 0..CASES / 2 {
        let degree = 1 + generator.below(3) as usize;
        let common = generator.small_polynomial_of_degree(degree, 20);
        let a = generator
            .small_polynomial(5, 20)
            .multiply(&common, &run)
            .unwrap();
        let b = generator
            .small_polynomial(5, 20)
            .multiply(&common, &run)
            .unwrap();
        let g = check_gcd(&a, &b);
        if !a.is_zero() && !b.is_zero() {
            assert!(g.divide_exact(&common, &run).is_ok(), "{a:?} {b:?} {g:?}");
        }
    }
}

#[test]
fn large_coefficients_need_several_primes() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(141);
    for _ in 0..2 {
        let common = generator
            .polynomial(4, 3)
            .add(&polynomial(&[0, 0, 0, 0, 1]));
        let a = generator.polynomial(4, 3).multiply(&common, &run).unwrap();
        let b = generator.polynomial(4, 3).multiply(&common, &run).unwrap();
        let g = check_gcd(&a, &b);
        if !a.is_zero() && !b.is_zero() {
            assert!(g.divide_exact(&common, &run).is_ok());
        }
    }
}

#[test]
fn stops_when_the_run_expires() {
    let _test = verin_test_support::start();
    let a = polynomial(&[-1, 0, 1]);
    let b = polynomial(&[1, 2, 1]);
    assert!(a.gcd(&b, &expired_run()).is_err());
}

#[test]
#[ignore = "slow: gcds of larger random products"]
fn sweep_gcds() {
    let run = run();
    let mut generator = Generator::new(142);
    for _ in 0..MANY_CASES / 10 {
        let common = generator.polynomial(10, 2);
        let a = generator.polynomial(12, 2).multiply(&common, &run).unwrap();
        let b = generator.polynomial(12, 2).multiply(&common, &run).unwrap();
        let g = check_gcd(&a, &b);
        if !a.is_zero() && !b.is_zero() && !common.is_zero() {
            assert!(
                g.divide_exact(&common.primitive_part(&run).unwrap(), &run)
                    .is_ok()
            );
        }
    }
}

#[test]
fn dense_gcd_rejects_extra_common_factors_in_a_prime_image() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(192);
    let common = generator.small_polynomial_of_degree(37, 12);
    let a = generator.small_polynomial_of_degree(44, 6);
    // The cofactors are coprime in Q[x], but coincide in the small prime image.
    let b = a.add(&polynomial(&[8191]));
    let f = common.multiply(&a, &run).unwrap();
    let g = common.multiply(&b, &run).unwrap();
    let (divisor, left, right) = f.gcd(&g, &run).unwrap();
    assert_eq!(divisor.multiply(&left, &run).unwrap(), f);
    assert_eq!(divisor.multiply(&right, &run).unwrap(), g);
    assert_eq!(
        divisor.primitive_part(&run).unwrap(),
        if common.leading_coefficient().is_negative() {
            common.primitive_part(&run).unwrap().negate()
        } else {
            common.primitive_part(&run).unwrap()
        }
    );
}

#[test]
#[ignore = "slow: exact cofactors of degree-20,000 dense products"]
fn large_dense_products_return_exact_cofactors() {
    let run = run();
    let mut generator = Generator::new(278);
    for (n, leading, constant_difference) in [
        (10_000, None, 1),
        (1_100, Some(9), 1),
        (1_100, Some(5), 127),
    ] {
        let mut common = generator.small_polynomial_of_degree(n, 9);
        let mut left = generator.small_polynomial_of_degree(n, 9);
        if let Some(leading) = leading {
            // With leading=9, scaling by gcd(lc(f), lc(g)) alone wraps
            // the divisor's constant coefficient into another residue mod 127.
            let mut coefficients = common.coefficients().to_vec();
            coefficients[0] = Integer::from_i64(-9);
            coefficients[n] = Integer::from_i64(2);
            common = IntegerPolynomial::new(coefficients);
            let mut coefficients = left.coefficients().to_vec();
            coefficients[n] = Integer::from_i64(leading);
            left = IntegerPolynomial::new(coefficients);
        }
        let common = if common.leading_coefficient().is_negative() {
            common.negate()
        } else {
            common
        };
        // The cofactors differ by a nonzero constant, so are coprime over Q.
        // A difference of 127 still makes them identical in that prime image.
        let right = left.add(&polynomial(&[constant_difference]));
        let f = common.multiply(&left, &run).unwrap();
        let g = common.multiply(&right, &run).unwrap();
        assert_eq!(f.gcd(&g, &run).unwrap(), (common, left, right));
    }
}

#[test]
#[ignore = "slow: GCD of wide dense products"]
fn wide_dense_gcd_recovers_the_divisor_and_both_cofactors() {
    let _test = verin_test_support::start();
    // Check a narrow-prime collision, a transform-prime collision, and
    // wide inputs with both large and small planted common divisors.
    for (degree, cofactor, prime) in [
        (16_400, 16_400, 127),
        (24_400, 24_400, 65_537),
        (26_000, 26_000, 65_537),
        (34_000, 33_600, 65_537),
        (1_024, 50_000, 65_537),
    ] {
        assert_dense_gcd(degree, cofactor, 7, 257, prime);
    }
}

#[test]
fn dense_gcd_with_coefficients_across_the_balanced_residue_boundary() {
    let _test = verin_test_support::start();
    assert_dense_gcd(120, 120, 4_100, 29, 65_537);
}

fn assert_dense_gcd(degree: usize, n: usize, bound: i64, difference: usize, prime: i64) {
    let run = run();
    let mut generator = Generator::new(320);
    let common = generator
        .small_polynomial_of_degree(degree, 8)
        .primitive_part(&run)
        .unwrap();
    let common = if common.leading_coefficient().is_negative() {
        common.negate()
    } else {
        common
    };
    // Unit leading coefficients keep both degrees modulo 2. The right
    // cofactor reduces to x^n and the left has constant term 1 there.
    // Negate the left cofactor to exercise signed quotient recovery.
    let monic = |mut coefficients: Vec<Integer>| {
        coefficients.push(Integer::ONE);
        IntegerPolynomial::new(coefficients)
    };
    let a =
        monic(
            std::iter::once(Integer::ONE)
                .chain((1..n).map(|_| {
                    Integer::from_i64(generator.below((2 * bound + 1) as u64) as i64 - bound)
                }))
                .collect(),
        )
        .negate();
    let b = monic(
        (0..n)
            .map(|_| Integer::from_i64(2 * (generator.below(9) as i64 - 4)))
            .collect(),
    );
    let shorter = monic(b.coefficients()[..n - difference].to_vec());
    let left = common.multiply(&a, &run).unwrap();
    // The last pair is coprime over Q but has identical prime images.
    // A modular factor is not evidence of exact divisibility.
    for b in [b, shorter, a.add(&polynomial(&[prime]))] {
        let right = common.multiply(&b, &run).unwrap();
        assert_eq!(
            left.gcd(&right, &run).unwrap(),
            (common.clone(), a.clone(), b)
        );
    }
}
