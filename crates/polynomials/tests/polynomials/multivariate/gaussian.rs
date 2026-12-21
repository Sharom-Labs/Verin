//! Greatest common divisors over the Gaussian integers.

use verin_polynomials::{MonomialOrder, MultivariateGaussianPolynomial};

use crate::support::{Generator, MANY_CASES, expired_run, run, sparse};

type Gaussian = MultivariateGaussianPolynomial;

fn gaussian(count: usize, real: &str, imaginary: &str) -> Gaussian {
    Gaussian::new(sparse(count, real), sparse(count, imaginary)).unwrap()
}

/// Divides both, multiplies back, cofactors coprime, normalized leading
/// coefficient (positive real part, nonnegative imaginary part).
fn assert_gcd(a: &Gaussian, b: &Gaussian) -> Gaussian {
    let (g, left, right) = a.gcd(b, &run()).unwrap();
    assert_eq!(g.multiply(&left, &run()).unwrap(), *a);
    assert_eq!(g.multiply(&right, &run()).unwrap(), *b);
    if !left.is_zero() && !right.is_zero() {
        let (unit, _, _) = left.gcd(&right, &run()).unwrap();
        assert_eq!(unit, gaussian(g.variable_count(), "1", "0"));
    }
    g
}

fn random(generator: &mut Generator, count: usize) -> Gaussian {
    Gaussian::new(
        generator.sparse_polynomial(count, 3, 2),
        generator.sparse_polynomial(count, 3, 2),
    )
    .unwrap()
}

#[test]
fn common_gaussian_factors() {
    let _test = verin_test_support::start();
    // x^2 + 1 = (x + i)(x - i).
    let a = gaussian(1, "x^2 + 1", "0");
    let b = gaussian(1, "x", "-1");
    assert_eq!(assert_gcd(&a, &b), gaussian(1, "x", "-1"));
    // Leading coefficient i normalizes to 1: i x + 1 = i (x - i).
    let c = gaussian(1, "1", "x");
    assert_eq!(assert_gcd(&a, &c), gaussian(1, "x", "-1"));
    // Contents: gcd(2, 1 + i) = 1 + i.
    let d = gaussian(2, "2*x + 2*y", "0");
    let e = gaussian(2, "x + y", "x + y");
    assert_eq!(assert_gcd(&d, &e), gaussian(2, "x + y", "x + y"));
}

#[test]
fn integer_inputs_agree_with_the_integer_gcd() {
    let _test = verin_test_support::start();
    let a = gaussian(2, "x^2 - y^2", "0");
    let b = gaussian(2, "x^2 + 2*x*y + y^2", "0");
    assert_eq!(assert_gcd(&a, &b), gaussian(2, "x + y", "0"));
}

#[test]
fn zeros() {
    let _test = verin_test_support::start();
    let zero = Gaussian::zero(1, MonomialOrder::Lexicographic);
    let a = gaussian(1, "-x", "1");
    assert_eq!(assert_gcd(&zero, &a), gaussian(1, "x", "-1"));
    let (g, _, _) = zero.gcd(&zero, &run()).unwrap();
    assert!(g.is_zero());
}

#[test]
fn products_with_a_common_factor() {
    let _test = verin_test_support::start();
    common_factor_cases(1, 2);
}

#[test]
#[ignore = "slow: many random Gaussian gcds"]
fn products_with_a_common_factor_sweep() {
    common_factor_cases(MANY_CASES / 10, 3);
}

fn common_factor_cases(cases: usize, count: usize) {
    let mut generator = Generator::new(31);
    for _ in 0..cases {
        let h = random(&mut generator, count);
        let u = random(&mut generator, count);
        let v = random(&mut generator, count);
        if h.is_zero() || u.is_zero() || v.is_zero() {
            continue;
        }
        let a = h.multiply(&u, &run()).unwrap();
        let b = h.multiply(&v, &run()).unwrap();
        let g = assert_gcd(&a, &b);
        assert!(g.divide_exact(&h, &run()).unwrap().is_some());
    }
}

#[test]
#[ignore = "slow: a dense modular gcd in four variables"]
fn the_benchmark_shape() {
    // f = (-i x - 2 y z - i (1 - w)) * (-x + i y), and so on, in x, y, z, w.
    let d = gaussian(4, "-x", "y");
    let f = gaussian(4, "-2*y*z", "-x + w - 1");
    let g = gaussian(4, "-2*y*z - 2*y", "-x^2 + w - 2");
    let a = f.multiply(&d, &run()).unwrap();
    let b = g.multiply(&d, &run()).unwrap();
    assert_eq!(assert_gcd(&a, &b), gaussian(4, "x", "-y"));
}

#[test]
fn interrupted_runs_stop() {
    let _test = verin_test_support::start();
    let a = gaussian(1, "x^2 + 1", "0");
    let b = gaussian(1, "x", "-1");
    assert!(a.gcd(&b, &expired_run()).is_err());
}

#[test]
#[ignore = "slow: dense Gaussian products and coprime cofactors"]
fn monic_quadratics_keep_gaussian_content_and_cofactors() {
    let real = sparse(4, "y + z + w + 1").power(5, &run()).unwrap();
    let imaginary = sparse(4, "2*y - z + w + 2").power(5, &run()).unwrap();
    let shared = Gaussian::new(real.add(&sparse(4, "x")).unwrap(), imaginary).unwrap();
    let left = gaussian(4, "x + y + 2", "z + w + 3");
    let right = gaussian(4, "x + 2*y + 2", "z + w + 2");
    let a = shared
        .multiply(&left, &run())
        .unwrap()
        .multiply(&gaussian(4, "0", "2"), &run())
        .unwrap();
    let b = shared
        .multiply(&right, &run())
        .unwrap()
        .multiply(&gaussian(4, "3", "3"), &run())
        .unwrap();
    let expected = shared
        .multiply(&gaussian(4, "1", "1"), &run())
        .unwrap()
        .normalized();
    assert_eq!(assert_gcd(&a, &b), expected);
}

#[test]
#[ignore = "slow: wide dividend in a different Gaussian polynomial ring"]
fn exact_division_rejects_a_divisor_from_a_different_ring() {
    let real = sparse(2, "y + 1").power(128, &run()).unwrap();
    let a = Gaussian::new(real, sparse(2, "0")).unwrap();
    let b = gaussian(3, "z + 1", "1");
    assert_eq!(
        a.divide_exact(&b, &run()),
        Err(verin_polynomials::PolynomialError::DifferentRings)
    );
}
