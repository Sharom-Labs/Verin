//! The heuristic gcd (Char, Geddes, and Gonnet 1989; Geddes, Czapor, and
//! Labahn, section 7.7): evaluate the last variable at a large integer
//! `xi`, take the gcd of the images recursively, and read the gcd and
//! cofactors back from their balanced base-`xi` digits.
//!
//! With primitive inputs and `xi > 1 + 2 min(|a|, |b|)`, a recovered `G`
//! that divides both is their gcd (their theorem 7.7). Here the recovered
//! integer content of `G` (a spurious factor of the integer gcd) moves to
//! the cofactors, which must then multiply back (`G * A = a`,
//! `G * B = b`), proving division. A few `xi` are tried; then the caller
//! falls back to Brown's algorithm. Fast when the inputs are sparse or
//! small, since the work is a few big-integer evaluations.

use cedar_arithmetic::Integer;
use cedar_execution::Run;

use crate::multivariate::variables::{divide_coefficients, height, leading_coefficient, scale};
use crate::{Monomial, MonomialOrder, MultivariateIntegerPolynomial, PolynomialError};

/// Evaluation points tried per level.
const ATTEMPTS: usize = 6;

/// Larger evaluation points are left to Brown's algorithm.
const MAXIMUM_POINT_BITS: u64 = 6000;

type Triple = (
    MultivariateIntegerPolynomial,
    MultivariateIntegerPolynomial,
    MultivariateIntegerPolynomial,
);

/// `(g, a / g, b / g)` for nonzero lexicographic `a`, `b` in the first
/// `level` variables, or `None` when the heuristic gives up.
pub(crate) fn heuristic_gcd(
    a: &MultivariateIntegerPolynomial,
    b: &MultivariateIntegerPolynomial,
    level: usize,
    run: &Run,
) -> Result<Option<Triple>, PolynomialError> {
    run.check()?;
    let count = a.variable_count();
    let left_content = a.content(run)?;
    let right_content = b.content(run)?;
    let content = left_content.gcd(&right_content, run)?;
    let left_scale = divide(&left_content, &content, run)?;
    let right_scale = divide(&right_content, &content, run)?;
    if level == 0 {
        // Constants: the cofactors keep the signs.
        let left_scale = divide(&leading_coefficient(a), &content, run)?;
        let right_scale = divide(&leading_coefficient(b), &content, run)?;
        let gcd = MultivariateIntegerPolynomial::constant(count, a.order(), content);
        let left = MultivariateIntegerPolynomial::constant(count, a.order(), left_scale);
        let right = MultivariateIntegerPolynomial::constant(count, a.order(), right_scale);
        return Ok(Some((gcd, left, right)));
    }
    let a = divide_coefficients(a, &left_content, run)?;
    let b = divide_coefficients(b, &right_content, run)?;
    let variable = level - 1;
    // The theorem needs `xi > 1 + 2 min(|a|, |b|)`; reading the cofactors
    // back needs `xi` above twice their coefficients, so start from the max.
    let larger = height(&a).max(height(&b));
    let mut point = larger.add(&larger).add(&Integer::from_i64(29));
    let mut attempt = 0;
    while attempt < ATTEMPTS {
        run.check()?;
        attempt += 1;
        if point.bit_length() > MAXIMUM_POINT_BITS {
            return Ok(None);
        }
        let left_image = evaluate(&a, variable, &point, run)?;
        let right_image = evaluate(&b, variable, &point, run)?;
        if !left_image.is_zero() && !right_image.is_zero() {
            let Some((gcd, left, right)) =
                heuristic_gcd(&left_image, &right_image, level - 1, run)?
            else {
                return Ok(None);
            };
            // The integer gcd of the images may carry a spurious integer
            // factor: drop it from the gcd and give it to the cofactors.
            let gcd = interpolate(&gcd, variable, &point, run)?;
            let spurious = gcd.content(run)?;
            let gcd = divide_coefficients(&gcd, &spurious, run)?;
            let left = interpolate(&scale(&left, &spurious, run)?, variable, &point, run)?;
            let right = interpolate(&scale(&right, &spurious, run)?, variable, &point, run)?;
            if gcd.multiply(&left, run)? == a && gcd.multiply(&right, run)? == b {
                return Ok(Some((
                    scale(&gcd, &content, run)?,
                    scale(&left, &left_scale, run)?,
                    scale(&right, &right_scale, run)?,
                )));
            }
        }
        // The growth factor of Char, Geddes, and Gonnet.
        let grown = point.multiply(&Integer::from_i64(73_794), run)?;
        point = divide(&grown, &Integer::from_i64(27_011), run)?;
    }
    Ok(None)
}

fn divide(dividend: &Integer, divisor: &Integer, run: &Run) -> Result<Integer, PolynomialError> {
    let (quotient, _) = dividend.divide_floor(divisor, run)?;
    Ok(quotient)
}

/// `x_variable = point`, keeping the variable with exponent zero.
fn evaluate(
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
fn interpolate(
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
