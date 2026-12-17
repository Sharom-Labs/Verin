//! Reduction by a list of divisors and zero-dimensionality.

use cedar_polynomials::{
    MonomialOrder, MultivariateIntegerPolynomial, MultivariateRationalPolynomial, PolynomialError,
    is_zero_dimensional,
};
use cedar_test_support::start;

use super::{parse, parse_all, to_rational};
use crate::support::{modulus, run};

const LEX: MonomialOrder = MonomialOrder::Lexicographic;
const REVERSE: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

fn rational(order: MonomialOrder, count: usize, text: &str) -> MultivariateRationalPolynomial {
    to_rational(&parse(order, count, text))
}

#[test]
fn quotients_and_remainder_multiply_back() {
    let _guard = start();
    let run = run();
    let f = rational(LEX, 2, "x^2*y + x*y^2 + y^2");
    let divisors = [rational(LEX, 2, "x*y - 1"), rational(LEX, 2, "y^2 - 1")];
    let (quotients, remainder) = f.reduce(&divisors, &run).unwrap();
    // Cox, Little, and O'Shea, section 2.3, example 4: remainder x + y + 1.
    assert_eq!(remainder, rational(LEX, 2, "x + y + 1"));
    assert_eq!(quotients[0], rational(LEX, 2, "x + y"));
    assert_eq!(quotients[1], rational(LEX, 2, "1"));
    let mut total = remainder.clone();
    for (quotient, divisor) in quotients.iter().zip(&divisors) {
        total = total
            .add(&quotient.multiply(divisor, &run).unwrap(), &run)
            .unwrap();
    }
    assert_eq!(total, f);
    let zero = MultivariateRationalPolynomial::zero(2, LEX);
    assert_eq!(
        f.reduce(&[zero], &run),
        Err(PolynomialError::DivisionByZero)
    );
}

#[test]
fn reduction_modulo_a_prime() {
    let _guard = start();
    let f = parse(LEX, 2, "x^2 + 3*y");
    let divisors = parse_all(LEX, 2, &["2*x + 1"]);
    // Modulo 5: x = -1/2 = 2, so x^2 + 3y = 4 + 3y.
    let (quotients, remainder) = f.reduce_modulo(&divisors, modulus(5), &run()).unwrap();
    assert_eq!(remainder, parse(LEX, 2, "3*y + 4"));
    assert_eq!(quotients.len(), 1);
}

#[test]
fn zero_dimensional_ideals() {
    let _guard = start();
    let leading = |polynomials: Vec<MultivariateIntegerPolynomial>| {
        MultivariateIntegerPolynomial::groebner_basis(&polynomials, &run())
            .unwrap()
            .iter()
            .map(|p| p.terms()[0].0.clone())
            .collect::<Vec<_>>()
    };
    assert!(is_zero_dimensional(&leading(parse_all(
        LEX,
        2,
        &["x", "y"]
    ))));
    assert!(!is_zero_dimensional(&leading(parse_all(
        LEX,
        2,
        &["x^3 + y^2"]
    ))));
    assert!(is_zero_dimensional(&leading(parse_all(
        REVERSE,
        2,
        &["x^2 + y^2 - 1", "x*y - 2"]
    ))));
    // The whole ring has no common zeros: dimension -1.
    assert!(!is_zero_dimensional(&leading(parse_all(
        LEX,
        2,
        &["x", "x - 1"]
    ))));
    assert!(!is_zero_dimensional(&[]));
}
