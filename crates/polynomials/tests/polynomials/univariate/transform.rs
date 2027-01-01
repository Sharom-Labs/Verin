//! Long products, divisions, and Bézout cofactors, which go through
//! number-theoretic transforms, against the quadratic methods.

use verin_arithmetic::Integer;
use verin_polynomials::{IntegerPolynomial, ModularPolynomial, PolynomialError};

use crate::support::{Generator, LARGE_PRIME, expired_run, integer, modulus, run};

/// A prime whose field has its own transform, so a product there needs no
/// Chinese remaindering.
const TRANSFORM_PRIME: u64 = 4_611_685_941_117_976_577;

fn long(generator: &mut Generator, length: usize, limbs: usize) -> IntegerPolynomial {
    let mut coefficients: Vec<Integer> =
        (1..length).map(|_| generator.coefficient(limbs)).collect();
    coefficients.push(integer(3));
    IntegerPolynomial::new(coefficients)
}

fn residues(generator: &mut Generator, m: u64, length: usize) -> ModularPolynomial {
    let mut coefficients: Vec<u64> = (1..length).map(|_| generator.next_u64()).collect();
    coefficients.push(1);
    ModularPolynomial::new(modulus(m), coefficients)
}

#[test]
fn long_integer_products_match_schoolbook() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(7301);
    for (left, right, limbs) in [(70, 70, 1), (65, 130, 1), (80, 64, 2)] {
        let a = long(&mut generator, left, limbs);
        let b = long(&mut generator, right, limbs);
        assert_eq!(
            a.multiply(&b, &run).unwrap(),
            a.multiply_schoolbook(&b, &run).unwrap()
        );
    }
    let a = long(&mut generator, 90, 1);
    assert_eq!(
        a.multiply(&a, &run).unwrap(),
        a.multiply_schoolbook(&a, &run).unwrap()
    );
}

/// The largest coefficient the bound allows: `n` equal extreme products,
/// with both signs.
#[test]
fn extreme_coefficients_keep_their_signs() {
    let _test = verin_test_support::start();
    let run = run();
    for (left, right) in [(true, true), (true, false)] {
        let extreme = |negative| {
            let value = Integer::from_sign_and_limbs(negative, vec![u64::MAX]);
            IntegerPolynomial::new(vec![value; 128])
        };
        let product = extreme(left).multiply(&extreme(right), &run).unwrap();
        let square = Integer::from_sign_and_limbs(false, vec![u64::MAX])
            .power(2, &run)
            .unwrap();
        assert_eq!(product.degree(), Some(254));
        for (power, coefficient) in product.coefficients().iter().enumerate() {
            let count = (power + 1).min(255 - power) as i64;
            let sign = if left == right { count } else { -count };
            assert_eq!(*coefficient, square.multiply(&integer(sign), &run).unwrap());
        }
    }
}

/// Lengths on both sides of three quarters of a power of two, where the
/// transform changes its modulus, with a factor longer than half of it.
#[test]
fn products_around_three_quarters_of_a_power_of_two() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(7311);
    for (left, right) in [(96, 97), (97, 97), (64, 129), (129, 64), (64, 130)] {
        let a = residues(&mut generator, TRANSFORM_PRIME, left);
        let b = residues(&mut generator, TRANSFORM_PRIME, right);
        assert_eq!(
            a.multiply(&b, &run).unwrap(),
            a.multiply_schoolbook(&b, &run).unwrap()
        );
    }
    let a = residues(&mut generator, TRANSFORM_PRIME, 90);
    assert_eq!(
        a.multiply(&a, &run).unwrap(),
        a.multiply_schoolbook(&a, &run).unwrap()
    );
}

/// Prime, composite, and even moduli up to the top of the word.
#[test]
fn long_modular_products_match_schoolbook() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(7302);
    for m in [
        TRANSFORM_PRIME,
        LARGE_PRIME,
        u64::MAX,
        u64::MAX - 1,
        1 << 32,
        1_000_003,
        65_537,
        2,
    ] {
        let a = residues(&mut generator, m, 150);
        let b = residues(&mut generator, m, 140);
        assert_eq!(
            a.multiply(&b, &run).unwrap(),
            a.multiply_schoolbook(&b, &run).unwrap(),
            "modulo {m}"
        );
    }
}

#[test]
fn long_exact_divisions_multiply_back() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(7303);
    let quotient = long(&mut generator, 210, 1);
    let divisor = long(&mut generator, 200, 1);
    let product = quotient.multiply(&divisor, &run).unwrap();
    assert_eq!(product.divide_exact(&divisor, &run).unwrap(), quotient);
    // One changed coefficient leaves a remainder.
    let changed = product.add(&IntegerPolynomial::variable());
    assert_eq!(
        changed.divide_exact(&divisor, &run),
        Err(PolynomialError::NotDivisible)
    );
}

/// The quotient exists over the rationals only: no prime image shows a
/// remainder, and the contents decide.
#[test]
fn a_rational_quotient_is_not_exact() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(7304);
    let quotient = long(&mut generator, 200, 1);
    let divisor = long(&mut generator, 200, 1);
    let product = quotient.multiply(&divisor, &run).unwrap();
    let five = integer(5);
    assert_eq!(
        product.divide_exact(&divisor.scale(&five, &run).unwrap(), &run),
        Err(PolynomialError::NotDivisible)
    );
    let scaled = product.scale(&five, &run).unwrap();
    assert_eq!(
        scaled
            .divide_exact(&divisor.scale(&five, &run).unwrap(), &run)
            .unwrap(),
        quotient
    );
}

/// `x^n - 1` over `x^m - 1`: sparse operands with a unit leading term and
/// quotients of ones, exact only when `m` divides `n`.
#[test]
fn cyclotomic_quotients() {
    let _test = verin_test_support::start();
    let run = run();
    let binomial = |n: usize| {
        let mut coefficients = vec![Integer::ZERO; n + 1];
        coefficients[0] = integer(-1);
        coefficients[n] = Integer::ONE;
        IntegerPolynomial::new(coefficients)
    };
    let quotient = binomial(600).divide_exact(&binomial(200), &run).unwrap();
    for (power, coefficient) in quotient.coefficients().iter().enumerate() {
        assert_eq!(*coefficient, integer(i64::from(power % 200 == 0)));
    }
    assert!(binomial(601).divide_exact(&binomial(200), &run).is_err());
}

#[test]
fn a_planted_gcd_of_wide_coefficients_is_found_with_cofactors() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(7305);
    let common = long(&mut generator, 40, 2);
    let left = long(&mut generator, 30, 2);
    let right = left.add(&IntegerPolynomial::constant(Integer::ONE));
    let a = common.multiply(&left, &run).unwrap();
    let b = common.multiply(&right, &run).unwrap();
    // `left` and `left + 1` are coprime.
    assert_eq!(a.gcd(&b, &run).unwrap(), (common, left, right));
}

#[test]
#[ignore = "slow: quadratic reference for long Bézout cofactors"]
fn long_bezout_cofactors() {
    let run = run();
    let mut generator = Generator::new(7306);
    for m in [TRANSFORM_PRIME, LARGE_PRIME, 65_537, 101] {
        let common = residues(&mut generator, m, 50);
        for (left, right) in [(900, 880), (700, 1000), (900, 900), (1200, 30)] {
            let a = residues(&mut generator, m, left)
                .multiply(&common, &run)
                .unwrap();
            let b = residues(&mut generator, m, right)
                .multiply(&common, &run)
                .unwrap();
            let (g, s, t) = a.extended_gcd(&b, &run).unwrap();
            let sum = s
                .multiply_schoolbook(&a, &run)
                .unwrap()
                .add(&t.multiply_schoolbook(&b, &run).unwrap())
                .unwrap();
            assert_eq!(sum, g);
            assert_eq!(g.leading_coefficient(), 1);
            assert!(g.divide_exact(&common, &run).is_ok());
            assert!(a.divide_exact(&g, &run).is_ok() && b.divide_exact(&g, &run).is_ok());
            assert!(s.degree() < b.degree() && t.degree() < a.degree());
        }
    }
}

#[test]
fn transforms_stop_when_the_run_expires() {
    let _test = verin_test_support::start();
    let p = residues(&mut Generator::new(7307), LARGE_PRIME, 400);
    assert!(matches!(
        p.multiply(&p, &expired_run()),
        Err(PolynomialError::Interrupted(_))
    ));
}

/// Values of long polynomials against the closed form of a geometric sum,
/// at lengths around the blocks of the evaluation.
#[test]
fn long_polynomials_evaluate_to_geometric_sums() {
    let _test = verin_test_support::start();
    let run = run();
    for length in [1, 31, 32, 33, 64, 65, 96, 97, 129, 200] {
        let ones = IntegerPolynomial::new(vec![Integer::ONE; length]);
        for point in [-3, -1, 0, 1, 2, 10] {
            // (x - 1) (1 + x + ... + x^(n - 1)) = x^n - 1.
            let value = ones.evaluate(&integer(point), &run).unwrap();
            let power = integer(point).power(length as u32, &run).unwrap();
            assert_eq!(
                value.multiply(&integer(point - 1), &run).unwrap(),
                power.subtract(&Integer::ONE)
            );
            if point == 1 {
                assert_eq!(value, integer(length as i64));
            }
        }
    }
}

/// Long modular divisions; the quotient and the remainder are unique, so
/// the identity and the degree decide. The composite modulus has an
/// invertible leading coefficient.
#[test]
#[ignore = "slow: modular divisions of degree 2,100"]
fn long_modular_divisions_multiply_back() {
    let run = run();
    let mut generator = Generator::new(7317);
    for m in [TRANSFORM_PRIME, LARGE_PRIME, 1_000_003 * 1_000_033] {
        let divisor = residues(&mut generator, m, 1030).scale(7);
        let dividend = residues(&mut generator, m, 2100);
        let (quotient, remainder) = dividend.divide_with_remainder(&divisor, &run).unwrap();
        assert!(remainder.degree() < divisor.degree());
        assert_eq!(
            quotient
                .multiply(&divisor, &run)
                .unwrap()
                .add(&remainder)
                .unwrap(),
            dividend
        );
        // With the remainder removed the division is exact.
        let exact = dividend.subtract(&remainder).unwrap();
        assert_eq!(exact.divide_exact(&divisor, &run).unwrap(), quotient);
    }
}
