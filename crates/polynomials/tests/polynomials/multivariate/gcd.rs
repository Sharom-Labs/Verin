//! Greatest common divisors of multivariate integer polynomials.

use cedar_arithmetic::Integer;
use cedar_polynomials::{MonomialOrder, MultivariateIntegerPolynomial, PolynomialError};

use crate::support::{CASES, Generator, expired_run, integer, product, run, sparse};

type Polynomial = MultivariateIntegerPolynomial;

/// The gcd multiplies back with its cofactors and has a positive leading
/// coefficient.
fn assert_gcd(a: &Polynomial, b: &Polynomial) -> (Polynomial, Polynomial, Polynomial) {
    let (g, left, right) = a.gcd(b, &run()).unwrap();
    assert_eq!(g.multiply(&left, &run()).unwrap(), *a);
    assert_eq!(g.multiply(&right, &run()).unwrap(), *b);
    if let Some((_, coefficient)) = g.leading_term() {
        assert!(!coefficient.is_negative());
    }
    (g, left, right)
}

#[test]
fn difference_and_sum_of_squares() {
    let a = sparse(2, "x^2 - y^2");
    let b = sparse(2, "x^2 + 2*x*y + y^2");
    let (g, left, right) = assert_gcd(&a, &b);
    assert_eq!(g, sparse(2, "x + y"));
    assert_eq!(left, sparse(2, "x - y"));
    assert_eq!(right, sparse(2, "x + y"));
}

#[test]
fn contents_and_signs() {
    let a = sparse(3, "-6*x*y*z - 6*z");
    let b = sparse(3, "4*x^2*y^2*z - 4*z");
    let (g, _, _) = assert_gcd(&a, &b);
    assert_eq!(g, sparse(3, "2*x*y*z + 2*z"));
    let zero = Polynomial::zero(3, MonomialOrder::Lexicographic);
    let (g, left, right) = assert_gcd(&zero, &a);
    assert_eq!(g, a.negate());
    assert!(left.is_zero());
    assert_eq!(
        right,
        Polynomial::constant(3, MonomialOrder::Lexicographic, integer(-1))
    );
    let (g, _, _) = zero.gcd(&zero, &run()).unwrap();
    assert!(g.is_zero());
}

#[test]
fn coprime_polynomials_have_gcd_one() {
    let a = sparse(3, "x^2*y + z + 1");
    let b = sparse(3, "x*z^2 - y");
    let (g, _, _) = assert_gcd(&a, &b);
    assert_eq!(
        g,
        Polynomial::constant(3, MonomialOrder::Lexicographic, Integer::ONE)
    );
}

#[test]
fn graded_order_is_kept() {
    let order = MonomialOrder::GradedReverseLexicographic;
    let a = sparse(2, "x^2 - y^2").with_order(order);
    let b = sparse(2, "x*y + y^2").with_order(order);
    let (g, left, _) = assert_gcd(&a, &b);
    assert_eq!(g.order(), order);
    assert_eq!(g, sparse(2, "x + y").with_order(order));
    assert_eq!(left.order(), order);
}

#[test]
fn rings_must_match() {
    let a = sparse(2, "x");
    let b = sparse(3, "x");
    assert_eq!(a.gcd(&b, &run()), Err(PolynomialError::DifferentRings));
}

#[test]
fn cancellation_is_reported() {
    let a = sparse(2, "x^2 - y^2");
    let b = sparse(2, "x + y");
    assert!(matches!(
        a.gcd(&b, &expired_run()),
        Err(PolynomialError::Interrupted(_))
    ));
}

/// Huge coefficients push the heuristic past its size limit, so Brown's
/// modular algorithm combines many primes.
#[test]
#[ignore = "slow: about a hundred primes"]
fn huge_coefficients() {
    let big = "9".repeat(40);
    let common = sparse(3, &format!("{big}^50*x*y + z^2 - {big}"));
    let a = product(&[&common, &sparse(3, "x - y*z + 3")]);
    let b = product(&[&common, &sparse(3, "x*z + y^2")]);
    let (g, _, _) = assert_gcd(&a, &b);
    assert_eq!(g, common);
}

/// Degrees that make the dense modular algorithm interpolate in every
/// variable.
#[test]
#[ignore = "slow: dense trivariate products of degree 12"]
fn dense_common_factor() {
    let common = sparse(3, "x^4*y^3 + 2*z^4*x - 3*y^2*z + x*y*z^3 + 5");
    let a = product(&[&common, &common, &sparse(3, "x^3 + y^3 + z^3 + x*y*z - 1")]);
    let b = product(&[
        &common,
        &sparse(3, "x^2*y^2 - z + 7"),
        &sparse(3, "y - 2*x*z"),
    ]);
    let (g, _, _) = assert_gcd(&a, &b);
    assert_eq!(g, common);
}

#[test]
fn property_common_factors_are_recovered() {
    let mut generator = Generator::new(0x6cd);
    for _ in 0..CASES / 4 {
        let common = generator.sparse_polynomial(2, 2, 2);
        let a = product(&[&common, &generator.sparse_polynomial(2, 2, 2)]);
        let b = product(&[&common, &generator.sparse_polynomial(2, 2, 2)]);
        let (g, left, right) = assert_gcd(&a, &b);
        if a.is_zero() || b.is_zero() {
            continue;
        }
        // The common factor divides the gcd, and the cofactors are coprime.
        assert!(g.divide_exact(&common, &run()).is_ok());
        let (unit, _, _) = left.gcd(&right, &run()).unwrap();
        assert_eq!(unit.total_degree(), Some(0));
    }
}

#[test]
#[ignore = "slow: a sweep of random gcds in four variables"]
fn property_sweep() {
    let mut generator = Generator::new(0x51ee);
    for _ in 0..400 {
        let common = generator.sparse_polynomial(4, 4, 3);
        let a = product(&[&common, &generator.sparse_polynomial(4, 4, 3)]);
        let b = product(&[&common, &generator.sparse_polynomial(4, 4, 3)]);
        let (g, left, right) = assert_gcd(&a, &b);
        assert!(g.divide_exact(&common, &run()).is_ok());
        let (unit, _, _) = left.gcd(&right, &run()).unwrap();
        assert_eq!(unit.total_degree(), Some(0));
    }
}

/// Exponents with a common step are deflated first.
#[test]
fn powers_of_variables() {
    let common = sparse(3, "x^6 + y^6 + z^6 + 1");
    let a = product(&[&common, &sparse(3, "x^6 + y^6 + z^6 - 2")]);
    let b = product(&[&common, &sparse(3, "x^6 + y^6 + z^6 + 2")]);
    let (g, _, _) = assert_gcd(&a, &b);
    assert_eq!(g, common);
    let a = product(&[&sparse(2, "x^2 - y^4"), &sparse(2, "x^4 + y")]);
    let b = product(&[&sparse(2, "x^2 + y^2"), &sparse(2, "x^2 - y^4")]);
    let (g, _, _) = assert_gcd(&a, &b);
    assert_eq!(g, sparse(2, "x^2 - y^4"));
}

#[test]
fn spurious_integer_factors_of_the_images() {
    let d = sparse(2, "x*y - 1");
    let a = product(&[&d, &sparse(2, "x*y + 3")]);
    let b = product(&[&d, &sparse(2, "x*y - 3")]);
    assert_gcd(&a, &b);
}
