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
pub(crate) fn solve<K: Field>(
    k: &K,
    rows: &[Vec<Polynomial<K::Element>>],
    right: &[Polynomial<K::Element>],
) -> Result<Option<Solution<K::Element>>> {
    if right.len() != rows.len() {
        return Err(Error::Internal("a linear system is not square"));
    }
    let right = right.iter().map(|value| vec![value.clone()]).collect();
    Ok(eliminate(k, rows, right)?.map(|found| Solution {
        solution: found.rows.into_iter().flatten().collect(),
        determinant: found.determinant,
    }))
}

struct Eliminated<E> {
    /// The right sides, now solutions, by rows.
    rows: Vec<Vec<Polynomial<E>>>,
    determinant: Polynomial<E>,
}

/// Gauss–Jordan elimination with Bareiss' exact divisions, for several right
/// sides at once, given by rows: after step `s` every entry is, up to sign,
/// a minor of the matrix of order `s + 1`, so dividing by the previous pivot
/// is exact, and all pivots so far are equal. `None` for a singular matrix.
///
/// Columns left of the pivot are not computed, and a row with a zero in
/// the pivot's column is only scaled.
fn eliminate<K: Field>(
    k: &K,
    rows: &[Vec<Polynomial<K::Element>>],
    right: Vec<Vec<Polynomial<K::Element>>>,
) -> Result<Option<Eliminated<K::Element>>> {
    let size = rows.len();
    if rows.iter().any(|row| row.len() != size) {
        return Err(Error::Internal("a linear system is not square"));
    }
    let mut table: Vec<Vec<Polynomial<K::Element>>> = Vec::with_capacity(size);
    for (row, values) in rows.iter().zip(right) {
        let mut row = row.clone();
        row.extend(values);
        table.push(row);
    }
    let mut previous = Polynomial::one(k);
    for step in 0..size {
        k.run().check()?;
        // Any nonzero pivot will do, and one of low degree costs least.
        let Some(pivot_row) = (step..size)
            .filter(|&row| !table[row][step].is_zero())
            .min_by_key(|&row| table[row][step].degree_or_zero())
        else {
            return Ok(None);
        };
        table.swap(step, pivot_row);
        let pivots = table[step].clone();
        let pivot = &pivots[step];
        let unchanged = *pivot == previous;
        for (index, row) in table.iter_mut().enumerate() {
            if index == step || (unchanged && row[step].is_zero()) {
                continue;
            }
            let factor = row[step].clone();
            for (entry, other) in row.iter_mut().zip(&pivots).skip(step + 1) {
                let mut value = polynomial::multiply(k, pivot, entry)?;
                if !factor.is_zero() && !other.is_zero() {
                    let product = polynomial::multiply(k, &factor, other)?;
                    value = polynomial::subtract(k, &value, &product)?;
                }
                if !value.is_zero() {
                    value = polynomial::divide_exact(k, &value, &previous)?;
                }
                *entry = value;
            }
            row[step] = Polynomial::zero();
        }
        previous = pivots[step].clone();
    }
    Ok(Some(Eliminated {
        rows: table
            .into_iter()
            .map(|mut row| row.split_off(size))
            .collect(),
        determinant: previous,
    }))
}

/// The determinant up to sign, zero for a singular matrix.
pub(crate) fn determinant<K: Field>(
    k: &K,
    rows: &[Vec<Polynomial<K::Element>>],
) -> Result<Polynomial<K::Element>> {
    let nothing = vec![Vec::new(); rows.len()];
    Ok(match eliminate(k, rows, nothing)? {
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
    let unit = (0..size)
        .map(|index| {
            let mut row = vec![Polynomial::zero(); size];
            row[index] = Polynomial::one(k);
            row
        })
        .collect();
    Ok(eliminate(k, rows, unit)?.map(|found| Inverse {
        columns: transpose(&found.rows),
        determinant: found.determinant,
    }))
}

/// The transpose of a square matrix.
pub(crate) fn transpose<E: Clone>(matrix: &[Vec<E>]) -> Vec<Vec<E>> {
    (0..matrix.len())
        .map(|index| matrix.iter().map(|line| line[index].clone()).collect())
        .collect()
}
