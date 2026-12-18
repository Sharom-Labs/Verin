//! Square-free decomposition over the integers (the polynomial core's Yun
//! algorithm in the first variable, contents decomposed recursively).

use verin_kernel::{Ctx, Error, Integer};

use super::IntegerPolynomial;
use crate::error::from_polynomial;

/// `(c, [(f, m), ...])` with `polynomial = c * Π f**m`, `c` an integer,
/// and each `f` primitive, square-free, of positive degree, with a
/// positive leading coefficient. The `f` of one multiplicity are pairwise
/// coprime; factors of the content come first.
pub(crate) fn square_free_decomposition(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
) -> Result<(Integer, Vec<(IntegerPolynomial, u32)>), Error> {
    let (constant, factors) = polynomial
        .square_free_decomposition(ctx.run())
        .map_err(from_polynomial)?;
    let factors = factors
        .into_iter()
        .map(|(factor, multiplicity)| (factor, u32::try_from(multiplicity).unwrap_or(u32::MAX)))
        .collect();
    Ok((constant, factors))
}
