//! Small dense linear algebra over a [`Field`]: what the undetermined
//! coefficients of the algorithms need.

use verin_kernel::Error;

use crate::field::Field;

/// A matrix in reduced row echelon form, without its zero rows.
pub struct Echelon<E> {
    pub rows: Vec<Vec<E>>,
    /// The pivot column of each row, increasing.
    pub pivots: Vec<usize>,
}

/// Gauss-Jordan elimination of `rows`, each of `columns` entries.
pub fn echelon<K: Field>(
    k: &K,
    rows: Vec<Vec<K::Element>>,
    columns: usize,
) -> Result<Echelon<K::Element>, Error> {
    let mut done: Vec<Vec<K::Element>> = Vec::new();
    let mut pivots = Vec::new();
    let mut rest = rows;
    for column in 0..columns {
        k.check()?;
        let Some(found) = rest.iter().position(|row| !k.is_zero(&row[column])) else {
            continue;
        };
        let pivot = rest.swap_remove(found);
        let inverse = k.inverse(&pivot[column])?;
        let pivot = pivot
            .iter()
            .map(|entry| k.multiply(entry, &inverse))
            .collect::<Result<Vec<_>, _>>()?;
        for row in done.iter_mut().chain(rest.iter_mut()) {
            eliminate(k, row, &pivot, column)?;
        }
        done.push(pivot);
        pivots.push(column);
    }
    Ok(Echelon { rows: done, pivots })
}

/// Subtracts the multiple of `pivot` (with a one at `column`) that clears
/// `row` at `column`.
fn eliminate<K: Field>(
    k: &K,
    row: &mut [K::Element],
    pivot: &[K::Element],
    column: usize,
) -> Result<(), Error> {
    let factor = row[column].clone();
    if k.is_zero(&factor) {
        return Ok(());
    }
    for (entry, p) in row.iter_mut().zip(pivot) {
        if !k.is_zero(p) {
            *entry = k.subtract(entry, &k.multiply(&factor, p)?)?;
        }
    }
    Ok(())
}

/// A basis of the vectors `v` of `columns` entries with `rows · v = 0`.
pub fn null_space<K: Field>(
    k: &K,
    rows: Vec<Vec<K::Element>>,
    columns: usize,
) -> Result<Vec<Vec<K::Element>>, Error> {
    let echelon = echelon(k, rows, columns)?;
    let mut basis = Vec::new();
    for free in (0..columns).filter(|column| !echelon.pivots.contains(column)) {
        let mut vector = vec![k.zero(); columns];
        vector[free] = k.one();
        for (row, &pivot) in echelon.rows.iter().zip(&echelon.pivots) {
            vector[pivot] = k.negate(&row[free])?;
        }
        basis.push(vector);
    }
    Ok(basis)
}

/// The determinant of a square matrix, by elimination.
pub fn determinant<K: Field>(k: &K, mut rows: Vec<Vec<K::Element>>) -> Result<K::Element, Error> {
    let mut product = k.one();
    let size = rows.len();
    for column in 0..size {
        k.check()?;
        let Some(found) = (column..size).find(|&row| !k.is_zero(&rows[row][column])) else {
            return Ok(k.zero());
        };
        if found != column {
            rows.swap(found, column);
            product = k.negate(&product)?;
        }
        let pivot = rows[column].clone();
        product = k.multiply(&product, &pivot[column])?;
        let inverse = k.inverse(&pivot[column])?;
        for row in rows.iter_mut().skip(column + 1) {
            if k.is_zero(&row[column]) {
                continue;
            }
            let factor = k.multiply(&row[column], &inverse)?;
            for (entry, p) in row.iter_mut().zip(&pivot).skip(column) {
                if !k.is_zero(p) {
                    *entry = k.subtract(entry, &k.multiply(&factor, p)?)?;
                }
            }
        }
    }
    Ok(product)
}

/// One solution of `rows · v = right`, or `None` when there is none.
pub fn solve<K: Field>(
    k: &K,
    rows: &[Vec<K::Element>],
    right: &[K::Element],
    columns: usize,
) -> Result<Option<Vec<K::Element>>, Error> {
    let augmented = rows
        .iter()
        .zip(right)
        .map(|(row, value)| {
            let mut row = row.clone();
            row.push(value.clone());
            row
        })
        .collect();
    let echelon = echelon(k, augmented, columns + 1)?;
    if echelon.pivots.last() == Some(&columns) {
        return Ok(None);
    }
    let mut vector = vec![k.zero(); columns];
    for (row, &pivot) in echelon.rows.iter().zip(&echelon.pivots) {
        vector[pivot] = row[columns].clone();
    }
    Ok(Some(vector))
}
