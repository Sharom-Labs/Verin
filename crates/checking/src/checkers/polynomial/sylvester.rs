//! Extracted Sylvester determinants over the Gaussian rationals: directly
//! for Gaussian coefficients, or after specializing the other atoms.

use cedar_kernel::{Ctx, Error};

use super::super::gaussian::Gaussian;
use super::arithmetic::Polynomial;
use crate::core::{
    matrix::PointMatrix,
    sylvester::{self, LastColumn},
};

/// Exact determinants of larger matrices are left to sample points.
const MAXIMUM_EXACT_SIZE: usize = 16;

/// A Sylvester determinant over Gaussian coefficient data.
pub(crate) fn point_determinant(
    f: Vec<Gaussian>,
    g: Vec<Gaussian>,
    j: usize,
    x: Gaussian,
    ctx: &Ctx<'_>,
) -> Result<Option<Gaussian>, Error> {
    Ok(sylvester::determinant(
        &column(f),
        &column(g),
        j,
        LastColumn::At(x),
        ctx.run(),
    )?)
}

fn column(entries: Vec<Gaussian>) -> PointMatrix {
    PointMatrix {
        rows: entries.len(),
        columns: 1,
        entries,
    }
}

/// Lower coefficient polynomials only when they are all constants.
pub(crate) fn gaussian_coefficients(p: &[Polynomial]) -> Option<Vec<Gaussian>> {
    p.iter().map(Polynomial::constant_value).collect()
}

/// When every coefficient is a Gaussian constant we can use the proved
/// determinant directly, without symbolic elimination. The matrix bound
/// keeps exact replay small; larger cases keep their pointwise fallback.
pub(crate) fn constant_subresultant(
    f: &[Polynomial],
    g: &[Polynomial],
    j: usize,
    ctx: &Ctx<'_>,
) -> Result<Option<Vec<Gaussian>>, Error> {
    debug_assert!(!f.is_empty() && !g.is_empty());
    if f.len() + g.len() - 2 - 2 * j > MAXIMUM_EXACT_SIZE {
        return Ok(None);
    }
    let (Some(f), Some(g)) = (gaussian_coefficients(f), gaussian_coefficients(g)) else {
        return Ok(None);
    };
    let (f, g) = (column(f), column(g));
    let mut result = Vec::with_capacity(j + 1);
    for k in 0..=j {
        let Some(value) = sylvester::determinant(&f, &g, j, LastColumn::Coefficient(k), ctx.run())?
        else {
            return Ok(None);
        };
        result.push(value);
    }
    Ok(Some(result))
}

pub(crate) fn constant_resultant(
    f: &[Polynomial],
    g: &[Polynomial],
    ctx: &Ctx<'_>,
) -> Result<Option<Gaussian>, Error> {
    if f.is_empty() || g.is_empty() {
        // The extracted zero-input convention depends only on the empty
        // input. No coefficients of the other input enter this determinant.
        return point_determinant(Vec::new(), Vec::new(), 0, Gaussian::ZERO, ctx);
    }
    Ok(constant_subresultant(f, g, 0, ctx)?.and_then(|mut entries| entries.pop()))
}
