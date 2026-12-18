//! Berkowitz's characteristic polynomial over the entry domain: the same
//! steps as `exact::berkowitz`, on polynomials.

use verin_kernel::Error;

use super::polynomial::{Arithmetic, Polynomial};

/// The coefficients of `det(x·I − M)`, leading first.
pub(crate) fn characteristic_coefficients(
    arithmetic: &mut Arithmetic<'_>,
    size: usize,
    entries: &[Polynomial],
) -> Result<Vec<Polynomial>, Error> {
    let at = |row: usize, column: usize| &entries[row * size + column];
    let mut coefficients = vec![Polynomial::one()];
    for step in 0..size {
        arithmetic.run.check()?;
        let start = size - 1 - step;
        let inner = size - start - 1;
        let mut column = vec![Polynomial::one(), at(start, start).negate()];
        let mut vector: Vec<Polynomial> = (start + 1..size)
            .map(|row| at(row, start).clone())
            .collect();
        let row_entries: Vec<&Polynomial> = (0..inner)
            .map(|index| at(start, start + 1 + index))
            .collect();
        for power in 0..inner {
            let vector_entries: Vec<&Polynomial> = vector.iter().collect();
            column.push(arithmetic.dot(&row_entries, &vector_entries)?.negate());
            if power + 1 < inner {
                let mut next = Vec::with_capacity(inner);
                for row in 0..inner {
                    let block: Vec<&Polynomial> = (0..inner)
                        .map(|index| at(start + 1 + row, start + 1 + index))
                        .collect();
                    next.push(arithmetic.dot(&block, &vector_entries)?);
                }
                vector = next;
            }
        }
        let mut next = Vec::with_capacity(column.len());
        for row in 0..column.len() {
            let count = row.min(coefficients.len() - 1) + 1;
            let left: Vec<&Polynomial> = (0..count).map(|index| &column[row - index]).collect();
            let right: Vec<&Polynomial> = coefficients[..count].iter().collect();
            next.push(arithmetic.dot(&left, &right)?);
        }
        coefficients = next;
    }
    Ok(coefficients)
}
