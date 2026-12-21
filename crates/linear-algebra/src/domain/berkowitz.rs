//! Berkowitz's characteristic polynomial over the entry domain: the same
//! steps as `exact::berkowitz`, on polynomials or, for matrices of
//! numbers, on Gaussian integers.

use verin_kernel::Error;

use super::elimination::{Ring, Value};

/// The coefficients of `det(x·I − M)`, leading first.
pub(crate) fn characteristic_coefficients<R: Ring>(
    ring: &mut R,
    size: usize,
    entries: &[R::Value],
) -> Result<Vec<R::Value>, Error> {
    let at = |row: usize, column: usize| &entries[row * size + column];
    let mut coefficients = vec![R::Value::one()];
    for step in 0..size {
        ring.run().check()?;
        let start = size - 1 - step;
        let inner = size - start - 1;
        let mut column = vec![R::Value::one(), at(start, start).negate()];
        let mut vector: Vec<R::Value> = (start + 1..size)
            .map(|row| at(row, start).clone())
            .collect();
        let row_entries: Vec<&R::Value> = (0..inner)
            .map(|index| at(start, start + 1 + index))
            .collect();
        for power in 0..inner {
            let vector_entries: Vec<&R::Value> = vector.iter().collect();
            column.push(ring.dot(&row_entries, &vector_entries)?.negate());
            if power + 1 < inner {
                let mut next = Vec::with_capacity(inner);
                for row in 0..inner {
                    let block: Vec<&R::Value> = (0..inner)
                        .map(|index| at(start + 1 + row, start + 1 + index))
                        .collect();
                    next.push(ring.dot(&block, &vector_entries)?);
                }
                vector = next;
            }
        }
        let mut next = Vec::with_capacity(column.len());
        for row in 0..column.len() {
            let count = row.min(coefficients.len() - 1) + 1;
            let left: Vec<&R::Value> = (0..count).map(|index| &column[row - index]).collect();
            let right: Vec<&R::Value> = coefficients[..count].iter().collect();
            next.push(ring.dot(&left, &right)?);
        }
        coefficients = next;
    }
    Ok(coefficients)
}
