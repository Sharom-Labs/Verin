//! Gröbner bases: known bases (stored from SymPy's tests), the properties
//! every reduced basis has, reduction, and zero-dimensionality.

mod extensions;
mod f4;
mod graded_certificate;
mod known;
mod properties;
mod reduce;
mod systems;

use verin_arithmetic::Rational;
use verin_polynomials::{
    MonomialOrder, MultivariateIntegerPolynomial, MultivariateRationalPolynomial,
};

use crate::support::{run, sparse};

/// `text` (in `x, y, z, w`, see `support::sparse`) in `order`.
pub fn parse(order: MonomialOrder, count: usize, text: &str) -> MultivariateIntegerPolynomial {
    sparse(count, text).with_order(order)
}

pub fn parse_all(
    order: MonomialOrder,
    count: usize,
    texts: &[&str],
) -> Vec<MultivariateIntegerPolynomial> {
    texts.iter().map(|text| parse(order, count, text)).collect()
}

pub fn to_rational(polynomial: &MultivariateIntegerPolynomial) -> MultivariateRationalPolynomial {
    let terms = polynomial
        .terms()
        .iter()
        .map(|(monomial, coefficient)| {
            (
                monomial.clone(),
                Rational::from_integer(coefficient.clone()),
            )
        })
        .collect();
    MultivariateRationalPolynomial::new(
        polynomial.variable_count(),
        polynomial.order(),
        terms,
        &run(),
    )
    .unwrap()
}
