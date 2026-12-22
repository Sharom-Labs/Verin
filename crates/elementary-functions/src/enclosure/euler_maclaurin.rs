//! Normalized even Bernoulli coefficients for Euler–Maclaurin sums.

use verin_arithmetic::Ball;
use verin_execution::Run;
use verin_kernel::Error;

use super::{
    balls::{one, zero},
    integrals::integer,
};

/// Compute B_(2k)/(2k)! for k=0..=degree using the even generating function
/// (t/2)coth(t/2). Multiply by sinh(t/2)/(t/2) and match cosh(t/2).
/// Ball operations include all roundoff in this triangular recurrence.
pub(super) fn even_coefficients(degree: usize, bits: u64, run: &Run) -> Result<Vec<Ball>, Error> {
    let mut sinh = vec![one()];
    let mut coefficients = vec![one()];
    for k in 1..=degree {
        run.check()?;
        let j = (2 * k) as i64;
        let denominator = Ball::from_dyadic(integer(4 * j * (j + 1)));
        let next = sinh[k - 1].divide(&denominator, bits, run)?;
        let rhs = next.multiply(&Ball::from_dyadic(integer(j + 1)), bits, run)?;
        sinh.push(next);
        let mut convolution = zero();
        for (a, b) in coefficients.iter().zip(sinh[1..].iter().rev()) {
            convolution = convolution.add(&a.multiply(b, bits, run)?, bits)?;
        }
        coefficients.push(rhs.subtract(&convolution, bits)?);
    }
    Ok(coefficients)
}
