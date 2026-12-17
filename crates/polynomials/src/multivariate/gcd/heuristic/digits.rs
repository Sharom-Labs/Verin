//! Evaluation of one variable at an integer and its inverse, reading a
//! polynomial back from the balanced base-`point` digits of its values.

use cedar_arithmetic::Integer;
use cedar_execution::Run;

use crate::{Monomial, MonomialOrder, MultivariateIntegerPolynomial, PolynomialError};

/// `x_variable = point`, keeping the variable with exponent zero.
pub(super) fn evaluate(
    polynomial: &MultivariateIntegerPolynomial,
    variable: usize,
    point: &Integer,
    run: &Run,
) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
    let degree = polynomial
        .terms()
        .iter()
        .map(|(monomial, _)| monomial.exponents()[variable])
        .max()
        .unwrap_or(0) as usize;
    let mut powers = Vec::with_capacity(degree + 1);
    powers.push(Integer::ONE);
    let mut index = 1;
    while index <= degree {
        let next = powers[index - 1].multiply(point, run)?;
        powers.push(next);
        index += 1;
    }
    let mut terms = Vec::with_capacity(polynomial.terms().len());
    for (monomial, coefficient) in polynomial.terms() {
        let mut exponents = monomial.exponents().to_vec();
        let power = exponents[variable] as usize;
        exponents[variable] = 0;
        terms.push((
            Monomial::new(exponents),
            coefficient.multiply(&powers[power], run)?,
        ));
    }
    MultivariateIntegerPolynomial::new(
        polynomial.variable_count(),
        MonomialOrder::Lexicographic,
        terms,
    )
}

/// The polynomial in `x_variable` whose coefficients are the balanced
/// base-`point` digits of each coefficient.
pub(super) fn interpolate(
    polynomial: &MultivariateIntegerPolynomial,
    variable: usize,
    point: &Integer,
    run: &Run,
) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
    let (half, _) = point.divide_floor(&Integer::from_i64(2), run)?;
    let mut terms = Vec::new();
    for (monomial, coefficient) in polynomial.terms() {
        let mut value = coefficient.clone();
        let mut power = 0u32;
        while !value.is_zero() {
            run.check()?;
            let (quotient, remainder) = value.divide_floor(point, run)?;
            let (digit, next) = if remainder > half {
                (remainder.subtract(point), quotient.add(&Integer::ONE))
            } else {
                (remainder, quotient)
            };
            if !digit.is_zero() {
                let mut exponents = monomial.exponents().to_vec();
                exponents[variable] = power;
                terms.push((Monomial::new(exponents), digit));
            }
            value = next;
            power += 1;
        }
    }
    MultivariateIntegerPolynomial::new(
        polynomial.variable_count(),
        MonomialOrder::Lexicographic,
        terms,
    )
}
