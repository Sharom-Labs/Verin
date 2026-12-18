//! Greatest common divisors over the integers: the polynomial core's
//! modular algorithms (heuristic gcd, then Brown's dense modular gcd;
//! one variable goes to the dense univariate algorithm).

use verin_kernel::{Ctx, Error};

use super::IntegerPolynomial;
use crate::error::from_polynomial;

/// The greatest common divisor, with the integer content's gcd included
/// and a positive leading coefficient (lexicographic). `gcd(0, 0) = 0`.
pub(crate) fn gcd(
    ctx: &Ctx<'_>,
    left: &IntegerPolynomial,
    right: &IntegerPolynomial,
) -> Result<IntegerPolynomial, Error> {
    let (gcd, _, _) = left.gcd(right, ctx.run()).map_err(from_polynomial)?;
    Ok(gcd)
}
