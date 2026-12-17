//! Sylvester and subresultant matrices and their determinants: exactly over
//! the reference polynomials (fraction-free Bareiss elimination), and at a
//! point over the Gaussian rationals (Gauss-Jordan from the matrix
//! checkers). The resultant and the subresultants are defined by these
//! determinants, so this is the definition rather than an algorithm, and
//! independent of `cedar-polynomials`' subresultant sequence.

use cedar_kernel::{Ctx, Error};

use super::super::gaussian::Gaussian;
use super::super::matrices::arithmetic::{PointMatrix, row_reduce};
use super::arithmetic::Polynomial;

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

/// [`exact_square`] at a point where the main variable is `x`.
pub(crate) fn point_square(
    rows: Vec<Vec<Gaussian>>,
    x: &Gaussian,
    ctx: &Ctx<'_>,
) -> Result<PointMatrix, Error> {
    let run = ctx.run();
    let size = rows.len();
    let mut entries = Vec::with_capacity(size * size);
    for row in rows {
        let mut last = Gaussian::ZERO;
        for entry in &row[size - 1..] {
            last = last.multiply(x, run)?.add(entry, run)?;
        }
        entries.extend(row.into_iter().take(size - 1));
        entries.push(last);
    }
    Ok(PointMatrix {
        rows: size,
        columns: size,
        entries,
    })
}

/// The determinant of a square matrix of Gaussian rationals.
pub(crate) fn point_determinant(matrix: &PointMatrix, ctx: &Ctx<'_>) -> Result<Gaussian, Error> {
    Ok(row_reduce(matrix, ctx.run())?.determinant)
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
