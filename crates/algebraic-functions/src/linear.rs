//! Square linear systems over `K[x]` without fractions (Bareiss).

use crate::error::{Error, Result};
use crate::field::Field;
use crate::polynomial::{self, Polynomial};

/// A solution `solution / determinant`.
pub(crate) struct Solution<E> {
    pub(crate) solution: Vec<Polynomial<E>>,
    /// Nonzero; the determinant of the matrix up to sign.
    pub(crate) determinant: Polynomial<E>,
}

/// Solves `rows · v = determinant · right` for a square matrix given by
/// its rows; `None` when it is singular.
///
/// Gauss–Jordan elimination with Bareiss' exact divisions: after step `s`
/// every entry is, up to sign, a minor of the matrix of order `s + 1`, so
/// dividing by the previous pivot is exact, and all pivots so far are
/// equal.
pub(crate) fn solve<K: Field>(
    k: &K,
    rows: &[Vec<Polynomial<K::Element>>],
    right: &[Polynomial<K::Element>],
) -> Result<Option<Solution<K::Element>>> {
    let size = rows.len();
    if right.len() != size || rows.iter().any(|row| row.len() != size) {
        return Err(Error::Internal("a linear system is not square"));
    }
    let mut table: Vec<Vec<Polynomial<K::Element>>> = Vec::with_capacity(size);
    for (row, value) in rows.iter().zip(right) {
        let mut row = row.clone();
        row.push(value.clone());
        table.push(row);
    }
    let mut previous = Polynomial::one(k);
    for step in 0..size {
        let Some(pivot_row) = (step..size).find(|&row| !table[row][step].is_zero()) else {
            return Ok(None);
        };
        table.swap(step, pivot_row);
        let pivots = table[step].clone();
        for (index, row) in table.iter_mut().enumerate() {
            if index == step {
                continue;
            }
            let factor = row[step].clone();
            for (entry, pivot) in row.iter_mut().zip(&pivots) {
                let value = polynomial::subtract(
                    k,
                    &polynomial::multiply(k, &pivots[step], entry)?,
                    &polynomial::multiply(k, &factor, pivot)?,
                )?;
                *entry = polynomial::divide_exact(k, &value, &previous)?;
            }
        }
        previous = pivots[step].clone();
    }
    let solution = table.into_iter().filter_map(|mut row| row.pop()).collect();
    Ok(Some(Solution {
        solution,
        determinant: previous,
    }))
}

/// The determinant up to sign, zero for a singular matrix.
pub(crate) fn determinant<K: Field>(
    k: &K,
    rows: &[Vec<Polynomial<K::Element>>],
) -> Result<Polynomial<K::Element>> {
    let right = vec![Polynomial::zero(); rows.len()];
    Ok(match solve(k, rows, &right)? {
        Some(found) => found.determinant,
        None => Polynomial::zero(),
    })
}

/// A matrix with polynomial entries times a polynomial: the inverse of
/// another one.
pub(crate) struct Inverse<E> {
    /// `columns / determinant` is the inverse.
    pub(crate) columns: Vec<Vec<Polynomial<E>>>,
    pub(crate) determinant: Polynomial<E>,
}

/// `None` for a singular matrix.
pub(crate) fn inverse<K: Field>(
    k: &K,
    rows: &[Vec<Polynomial<K::Element>>],
) -> Result<Option<Inverse<K::Element>>> {
    let size = rows.len();
    let mut columns = Vec::with_capacity(size);
    let mut determinant = Polynomial::one(k);
    for index in 0..size {
        let mut right = vec![Polynomial::zero(); size];
        right[index] = Polynomial::one(k);
        let Some(found) = solve(k, rows, &right)? else {
            return Ok(None);
        };
        columns.push(found.solution);
        // The same each time: the pivots don't depend on the right side.
        determinant = found.determinant;
    }
    Ok(Some(Inverse {
        columns,
        determinant,
    }))
}

/// The transpose of a square matrix.
pub(crate) fn transpose<E: Clone>(matrix: &[Vec<E>]) -> Vec<Vec<E>> {
    (0..matrix.len())
        .map(|index| matrix.iter().map(|line| line[index].clone()).collect())
        .collect()
}
