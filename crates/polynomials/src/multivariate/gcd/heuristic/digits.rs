//! Evaluation of one variable at an integer and its inverse, reading a
//! polynomial back from the balanced base-`point` digits of its values.

use verin_arithmetic::Integer;
use verin_execution::Run;

use crate::{MonomialOrder, MultivariateIntegerPolynomial, PolynomialError};

/// Largest `degree^2 * bits(point)` evaluated: twice the bits of the table
/// of powers, and the work of reading digits back from a value of full
/// degree.
const MAXIMUM_POWER_BITS: u64 = 1 << 34;

/// `x_variable = point`, keeping the variable with exponent zero, or `None`
/// when the powers of the point would be too large.
/// `x_variable` is the last variable that occurs, so (lexicographically)
/// the terms that meet are adjacent and the result needs no sorting.
pub(super) fn evaluate(
    polynomial: &MultivariateIntegerPolynomial,
    variable: usize,
    point: &Integer,
    run: &Run,
) -> Result<Option<MultivariateIntegerPolynomial>, PolynomialError> {
    let source = polynomial.terms();
    let degree = source
        .iter()
        .map(|(monomial, _)| monomial.exponents()[variable])
        .max()
        .unwrap_or(0) as usize;
    let size = (degree as u64)
        .saturating_mul(degree as u64)
        .saturating_mul(point.bit_length());
    if size > MAXIMUM_POWER_BITS {
        return Ok(None);
    }
    let mut powers = Vec::with_capacity(degree + 1);
    powers.push(Integer::ONE);
    let mut index = 1;
    while index <= degree {
        let next = powers[index - 1].multiply(point, run)?;
        powers.push(next);
        index += 1;
    }
    let mut terms = Vec::with_capacity(source.len());
    let mut index = 0;
    while index < source.len() {
        let (monomial, _) = &source[index];
        debug_assert!(monomial.exponents()[variable + 1..].iter().all(|&e| e == 0));
        let mut value = Integer::ZERO;
        let mut next = index;
        while next < source.len()
            && source[next].0.exponents()[..variable] == monomial.exponents()[..variable]
        {
            let (term, coefficient) = &source[next];
            let power = term.exponents()[variable] as usize;
            value = value.add(&coefficient.multiply(&powers[power], run)?);
            next += 1;
        }
        if !value.is_zero() {
            let monomial = monomial.with_exponent(variable, 0);
            terms.push((monomial, value));
        }
        index = next;
    }
    Ok(Some(MultivariateIntegerPolynomial::from_sorted_terms(
        polynomial.variable_count(),
        MonomialOrder::Lexicographic,
        terms,
    )))
}

/// The polynomial in `x_variable` whose coefficients are the balanced
/// base-`point` digits of each coefficient. `x_variable` does not occur
/// and the later ones neither, so the digits of each term, highest power
/// first, keep the lexicographic order.
pub(super) fn interpolate(
    polynomial: &MultivariateIntegerPolynomial,
    variable: usize,
    point: &Integer,
    run: &Run,
) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
    let (half, _) = point.divide_floor(&Integer::from_i64(2), run)?;
    let mut terms = Vec::new();
    let mut digits = Vec::new();
    for (monomial, coefficient) in polynomial.terms() {
        debug_assert!(monomial.exponents()[variable..].iter().all(|&e| e == 0));
        let mut value = coefficient.clone();
        digits.clear();
        while !value.is_zero() {
            run.check()?;
            let (quotient, remainder) = value.divide_floor(point, run)?;
            let (digit, next) = if remainder > half {
                (remainder.subtract(point), quotient.add(&Integer::ONE))
            } else {
                (remainder, quotient)
            };
            digits.push(digit);
            value = next;
        }
        let mut power = digits.len();
        while power > 0 {
            power -= 1;
            let digit = std::mem::replace(&mut digits[power], Integer::ZERO);
            if !digit.is_zero() {
                let monomial = monomial.with_exponent(variable, power as u32);
                terms.push((monomial, digit));
            }
        }
    }
    Ok(MultivariateIntegerPolynomial::from_sorted_terms(
        polynomial.variable_count(),
        MonomialOrder::Lexicographic,
        terms,
    ))
}
