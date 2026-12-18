//! Sylvester and subresultant matrices and their determinants: exactly over
//! the reference polynomials (fraction-free Bareiss elimination), and at a
//! point over the Gaussian rationals (Gauss-Jordan from the matrix
//! checkers). The resultant and the subresultants are defined by these
//! determinants, so this is the definition rather than an algorithm, and
//! independent of `cedar-polynomials`' subresultant sequence.

use cedar_kernel::{Ctx, Error};

use super::super::gaussian::Gaussian;
use super::arithmetic::Polynomial;
use crate::core::{
    matrix::PointMatrix,
    sylvester::{self, LastColumn},
};

/// Exact determinants of larger matrices are left to sample points.
const MAXIMUM_EXACT_SIZE: usize = 16;

/// The rows of the matrix of `S_j(f, g)`, `f` of degree `m` and `g` of
/// degree `n` (coefficients lowest first, `j <= min(m, n)`, `j < n` when
/// `j > 0`): `x^(n-j-1) f, ..., f, x^(m-j-1) g, ..., g`, each over the
/// columns of the powers `m + n - j - 1` down to `0`.
pub(crate) fn rows<T: Clone>(f: &[T], g: &[T], j: usize, zero: &T) -> Vec<Vec<T>> {
    let (m, n) = (f.len() - 1, g.len() - 1);
    let width = m + n - j;
    let mut rows = Vec::with_capacity(m + n - 2 * j);
    for (source, count) in [(f, n - j), (g, m - j)] {
        for shift in (0..count).rev() {
            let mut row = vec![zero.clone(); width];
            for (power, coefficient) in source.iter().enumerate() {
                row[width - 1 - (power + shift)] = coefficient.clone();
            }
            rows.push(row);
        }
    }
    rows
}

/// The square matrix whose determinant is `S_j` as a polynomial in the
/// main variable: the first `size - 1` columns, then each row's remaining
/// entries as a polynomial (`sum of row[c] x^(width - 1 - c)`). For
/// `j = 0` this is the Sylvester matrix itself.
pub(crate) fn exact_square(
    rows: Vec<Vec<Polynomial>>,
    variable: usize,
    ctx: &Ctx<'_>,
) -> Result<Vec<Vec<Polynomial>>, Error> {
    let size = rows.len();
    let mut square = Vec::with_capacity(size);
    for mut row in rows {
        let width = row.len();
        let mut last = row[size - 1].shift(variable, (width - size) as u32);
        for (column, entry) in row.iter().enumerate().skip(size) {
            last = last.add(&entry.shift(variable, (width - 1 - column) as u32), ctx)?;
        }
        row.truncate(size - 1);
        row.push(last);
        square.push(row);
    }
    Ok(square)
}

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
    Ok(constant_subresultant(f, g, 0, ctx)?.and_then(|mut entries| entries.pop()))
}

/// The determinant by Bareiss's fraction-free elimination (every division
/// is exact), or `None` when the matrix or its entries grow too large.
pub(crate) fn exact_determinant(
    mut matrix: Vec<Vec<Polynomial>>,
    width: usize,
    ctx: &Ctx<'_>,
) -> Result<Option<Polynomial>, Error> {
    let size = matrix.len();
    if size > MAXIMUM_EXACT_SIZE {
        return Ok(None);
    }
    let mut previous = Polynomial::constant(width, Gaussian::ONE);
    let mut negative = false;
    for k in 0..size {
        ctx.check()?;
        let Some(pivot) = (k..size).find(|&row| !matrix[row][k].is_zero()) else {
            return Ok(Some(Polynomial::constant(width, Gaussian::ZERO)));
        };
        if pivot != k {
            matrix.swap(k, pivot);
            negative = !negative;
        }
        for row in k + 1..size {
            for column in k + 1..size {
                let (Some(kept), Some(removed)) = (
                    matrix[row][column].multiply(&matrix[k][k], ctx)?,
                    matrix[row][k].multiply(&matrix[k][column], ctx)?,
                ) else {
                    return Ok(None);
                };
                let numerator = kept.add(&removed.negate(), ctx)?;
                let Some((quotient, remainder)) = previous.divide(&numerator, ctx)? else {
                    return Ok(None);
                };
                if !remainder.is_zero() {
                    return Ok(None);
                }
                matrix[row][column] = quotient;
            }
        }
        previous = matrix[k][k].clone();
    }
    let determinant = match size {
        0 => Polynomial::constant(width, Gaussian::ONE),
        _ => matrix[size - 1][size - 1].clone(),
    };
    Ok(Some(if negative {
        determinant.negate()
    } else {
        determinant
    }))
}
