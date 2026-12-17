//! A polynomial restricted to a segment `z(t) = start + t · direction`,
//! `t ∈ [0, 1]`: its real and imaginary parts as integer polynomials in `t`
//! (each scaled by the same positive integer, which changes no sign).
//!
//! With `L` the common denominator of the segment's coordinates, `S = L ·
//! start` and `D = L · direction` are Gaussian integers and
//! `L^n p(z(t)) = Σ c_j (S + t D)^j L^(n-j)`, computed by Horner's rule in
//! Gaussian-integer arithmetic (no fractions to reduce).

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
    let mut denominator = Integer::ONE;
    for part in [
        &start.real,
        &start.imaginary,
        &direction.real,
        &direction.imaginary,
    ] {
        denominator = least_common_multiple(&denominator, part.denominator(), run)?;
    }
    let start_real = scaled(&start.real, &denominator, run)?;
    let start_imaginary = scaled(&start.imaginary, &denominator, run)?;
    let direction_real = scaled(&direction.real, &denominator, run)?;
    let direction_imaginary = scaled(&direction.imaginary, &denominator, run)?;
    let coefficients = polynomial.coefficients();
    // Real and imaginary coefficient vectors of the running Horner value.
    let mut real: Vec<Integer> = Vec::with_capacity(coefficients.len());
    let mut imaginary: Vec<Integer> = Vec::with_capacity(coefficients.len());
    let mut scale = Integer::ONE;
    let mut index = coefficients.len();
    while index > 0 {
        index -= 1;
        run.check()?;
        // value = value · (S + t D) + c_index · L^(n - index)
        let mut next_real = vec![Integer::ZERO; real.len() + 1];
        let mut next_imaginary = vec![Integer::ZERO; real.len() + 1];
        for power in 0..real.len() {
            let (a, b) = (&real[power], &imaginary[power]);
            // (a + bi)(S_r + S_i i)
            next_real[power] = next_real[power].add(
                &a.multiply(&start_real, run)?
                    .subtract(&b.multiply(&start_imaginary, run)?),
            );
            next_imaginary[power] = next_imaginary[power].add(
                &a.multiply(&start_imaginary, run)?
                    .add(&b.multiply(&start_real, run)?),
            );
            next_real[power + 1] = next_real[power + 1].add(
                &a.multiply(&direction_real, run)?
                    .subtract(&b.multiply(&direction_imaginary, run)?),
            );
            next_imaginary[power + 1] = next_imaginary[power + 1].add(
                &a.multiply(&direction_imaginary, run)?
                    .add(&b.multiply(&direction_real, run)?),
            );
        }
        next_real[0] = next_real[0].add(&coefficients[index].multiply(&scale, run)?);
        scale = scale.multiply(&denominator, run)?;
        real = next_real;
        imaginary = next_imaginary;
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
