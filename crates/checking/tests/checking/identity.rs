//! The identity core must distinguish equal values from equal partial functions.
use cedar_arithmetic::Rational;
use cedar_checking::core::identity::{
    GaussianPolynomial as Pair, Obstruction, cross_products, vanish_together,
};
use cedar_execution::Run;
use cedar_polynomials::{
    MonomialOrder::Lexicographic, MultivariateRationalPolynomial as Q, PolynomialError,
};

fn linear(imaginary: Rational) -> Pair {
    Pair {
        real: Q::variable(1, Lexicographic, 0).unwrap(),
        imaginary: Q::constant(1, Lexicographic, imaginary),
    }
}
fn factor(p: Pair, k: u64) -> Obstruction {
    Obstruction {
        polynomial: p,
        exponent: k,
    }
}

#[test]
fn conjugate_factors_have_different_zero_sets() {
    let test = cedar_test_support::start();
    let run = Run::unlimited();
    let left = [factor(linear(Rational::ONE), 1)];
    let right = [factor(linear(Rational::ONE.negate()), 1)];
    let a = &left[0].polynomial;
    let b = &right[0].polynomial;
    assert!(cross_products(a, a, b, b, &run).unwrap());
    assert_eq!(
        vanish_together(&left, &right, &run),
        Err(PolynomialError::NotDivisible)
    );
    assert!(!cross_products(a, b, b, a, &run).unwrap());
    let zero = a.subtract(a, &run).unwrap();
    assert!(!cross_products(&zero, &zero, a, b, &run).unwrap());
    test.finish();
}

#[test]
fn a_product_of_repeated_factors_has_the_same_zeros_as_its_factors() {
    let test = cedar_test_support::start();
    let run = Run::unlimited();
    let x = linear(Rational::ZERO);
    let p = linear(Rational::ONE);
    let squared = p.positive_power(2, &run).unwrap();
    let mut left = [factor(x.multiply(&squared, &run).unwrap(), 2)];
    let right = [factor(x, 1), factor(p, 1)];
    assert!(vanish_together(&left, &right, &run).unwrap());
    assert!(vanish_together(&right, &left, &run).unwrap());
    left[0].exponent = 1;
    assert_eq!(
        vanish_together(&left, &right, &run),
        Err(PolynomialError::NotDivisible)
    );
    test.finish();
}
