//! Berkowitz's division-free characteristic polynomial over the rationals.
//!
//! For `M = [[a, R], [C, A]]` (with `a` a scalar), the coefficients of
//! `det(x·I − M)` are `T · coefficients(A)`, where `T` is the lower
//! triangular Toeplitz matrix with first column
//! `1, −a, −R·C, −R·A·C, ..., −R·A^(n−2)·C`. Starting from the trailing
//! `1 × 1` block and growing one row and column at a time gives the
//! polynomial in `O(n^4)` ring operations and no division, so the same
//! steps serve every commutative ring (see `symbolic::berkowitz`).
//!
//! Verification candidate, written in the Aeneas style.

use verin_execution::Run;
use verin_kernel::{Error, Rational};

use super::rational::RationalMatrix;

/// The coefficients of `det(x·I − M)`, leading first: `[1, c1, ..., cn]`.
pub fn characteristic_polynomial(
    matrix: &RationalMatrix,
    run: &Run,
) -> Result<Vec<Rational>, Error> {
    let size = matrix.rows;
    let mut coefficients = vec![Rational::ONE];
    for step in 0..size {
        let start = size - 1 - step;
        run.check()?;
        let column = toeplitz_column(matrix, start, run)?;
        coefficients = toeplitz_times(&column, &coefficients, run)?;
    }
    Ok(coefficients)
}

/// `1, −a, −R·C, −R·A·C, ...` for the block starting at `start`.
fn toeplitz_column(
    matrix: &RationalMatrix,
    start: usize,
    run: &Run,
) -> Result<Vec<Rational>, Error> {
    let size = matrix.rows;
    let inner = size - start - 1;
    let mut column = Vec::with_capacity(inner + 2);
    column.push(Rational::ONE);
    column.push(matrix.get(start, start).negate());
    // vector = A^k · C, starting at C.
    let mut vector = Vec::with_capacity(inner);
    for row in start + 1..size {
        vector.push(matrix.get(row, start).clone());
    }
    for power in 0..inner {
        let product = row_times(matrix, start, &vector, run)?;
        column.push(product.negate());
        if power + 1 < inner {
            vector = block_times(matrix, start, &vector, run)?;
        }
    }
    Ok(column)
}

/// `R · vector`, with `R` row `start` right of the diagonal.
fn row_times(
    matrix: &RationalMatrix,
    start: usize,
    vector: &[Rational],
    run: &Run,
) -> Result<Rational, Error> {
    let mut sum = Rational::ZERO;
    for (index, value) in vector.iter().enumerate() {
        let term = matrix.get(start, start + 1 + index).multiply(value, run)?;
        sum = sum.add(&term, run)?;
    }
    Ok(sum)
}

/// `A · vector`, with `A` the block below and right of `start`.
fn block_times(
    matrix: &RationalMatrix,
    start: usize,
    vector: &[Rational],
    run: &Run,
) -> Result<Vec<Rational>, Error> {
    let mut result = Vec::with_capacity(vector.len());
    for row in 0..vector.len() {
        result.push(block_row_times(matrix, start, row, vector, run)?);
    }
    Ok(result)
}

fn block_row_times(
    matrix: &RationalMatrix,
    start: usize,
    row: usize,
    vector: &[Rational],
    run: &Run,
) -> Result<Rational, Error> {
    let mut sum = Rational::ZERO;
    for (index, value) in vector.iter().enumerate() {
        let entry = matrix.get(start + 1 + row, start + 1 + index);
        sum = sum.add(&entry.multiply(value, run)?, run)?;
    }
    Ok(sum)
}

/// The lower triangular Toeplitz matrix with first column `column`
/// (`k + 1` entries) times `coefficients` (`k` entries).
fn toeplitz_times(
    column: &[Rational],
    coefficients: &[Rational],
    run: &Run,
) -> Result<Vec<Rational>, Error> {
    let mut result = Vec::with_capacity(column.len());
    for row in 0..column.len() {
        result.push(toeplitz_row(column, coefficients, row, run)?);
    }
    Ok(result)
}

fn toeplitz_row(
    column: &[Rational],
    coefficients: &[Rational],
    row: usize,
    run: &Run,
) -> Result<Rational, Error> {
    let mut sum = Rational::ZERO;
    for (index, coefficient) in coefficients.iter().enumerate() {
        if index <= row {
            sum = sum.add(&column[row - index].multiply(coefficient, run)?, run)?;
        }
    }
    Ok(sum)
}
