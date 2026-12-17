//! A polynomial restricted to a segment `z(t) = start + t · direction`,
//! `t ∈ [0, 1]`: its real and imaginary parts as integer polynomials in `t`
//! (each scaled by the same positive integer, which changes no sign).

use cedar_arithmetic::{Integer, Rational};
use cedar_execution::Run;

use super::gaussian::Gaussian;
use crate::{IntegerPolynomial, PolynomialError};

/// `(R, I)` with `c · p(start + t · direction) = R(t) + i I(t)`, `c > 0`.
pub(super) fn segment_parts(
    polynomial: &IntegerPolynomial,
    start: &Gaussian,
    direction: &Gaussian,
    run: &Run,
) -> Result<(IntegerPolynomial, IntegerPolynomial), PolynomialError> {
    let coefficients = polynomial.coefficients();
    let mut result: Vec<Gaussian> = Vec::with_capacity(coefficients.len());
    let mut index = coefficients.len();
    while index > 0 {
        index -= 1;
        run.check()?;
        // result = result · (start + direction · t) + c_index
        let mut next = vec![Gaussian::zero(); result.len() + 1];
        for (power, value) in result.iter().enumerate() {
            next[power] = next[power].add(&value.multiply(start, run)?, run)?;
            next[power + 1] = next[power + 1].add(&value.multiply(direction, run)?, run)?;
        }
        let constant = Gaussian::new(
            Rational::from_integer(coefficients[index].clone()),
            Rational::ZERO,
        );
        next[0] = next[0].add(&constant, run)?;
        result = next;
    }
    let mut denominator = Integer::ONE;
    for value in &result {
        for part in [&value.real, &value.imaginary] {
            denominator = least_common_multiple(&denominator, part.denominator(), run)?;
        }
    }
    let mut real = Vec::with_capacity(result.len());
    let mut imaginary = Vec::with_capacity(result.len());
    for value in &result {
        real.push(scaled(&value.real, &denominator, run)?);
        imaginary.push(scaled(&value.imaginary, &denominator, run)?);
    }
    Ok((
        IntegerPolynomial::new(real),
        IntegerPolynomial::new(imaginary),
    ))
}

fn least_common_multiple(a: &Integer, b: &Integer, run: &Run) -> Result<Integer, PolynomialError> {
    let divisor = a.gcd(b, run)?;
    let (quotient, _) = a.divide_floor(&divisor, run)?;
    Ok(quotient.multiply(b, run)?)
}

/// `value · denominator`, an integer when `denominator` is a multiple of
/// the value's denominator.
fn scaled(value: &Rational, denominator: &Integer, run: &Run) -> Result<Integer, PolynomialError> {
    let (factor, _) = denominator.divide_floor(value.denominator(), run)?;
    Ok(value.numerator().multiply(&factor, run)?)
}
