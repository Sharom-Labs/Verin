//! Gaussian elimination over `Z/pZ` for a prime `p < 2^63`: rank and
//! determinant modulo `p`.
//!
//! Used as a fast proof: the rank over the rationals is at least the rank
//! modulo any prime, and a determinant nonzero modulo `p` is nonzero.
//!
//! Verification candidate, written in the Aeneas style.

use verin_execution::{Interrupt, Run};
use verin_kernel::Integer;
use verin_number_theory::{Modulus, remainder_u64};

/// A dense matrix over `Z/pZ`, row-major, entries reduced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModularMatrix {
    pub rows: usize,
    pub columns: usize,
    pub entries: Vec<u64>,
}

impl ModularMatrix {
    /// The integer matrix reduced modulo `modulus`.
    pub fn reduce(rows: usize, columns: usize, integers: &[Integer], modulus: &Modulus) -> Self {
        let mut entries = Vec::with_capacity(integers.len());
        for value in integers {
            let magnitude = remainder_u64(&value.abs(), modulus.value());
            let residue = if value.is_negative() {
                modulus.negate(magnitude)
            } else {
                magnitude
            };
            entries.push(residue);
        }
        ModularMatrix {
            rows,
            columns,
            entries,
        }
    }

    /// The original row permutation and the independent columns found
    /// by elimination modulo a prime. The first `pivots.len()` rows
    /// together with those columns form a nonsingular minor.
    pub(super) fn pivot_profile(
        mut self,
        modulus: &Modulus,
        run: &Run,
    ) -> Result<(Vec<usize>, Vec<usize>), Interrupt> {
        let mut rows: Vec<_> = (0..self.rows).collect();
        let mut pivots = Vec::new();
        for column in 0..self.columns {
            run.check()?;
            let rank = pivots.len();
            if let Some(row) = find_pivot(&self, rank, column) {
                swap_rows(&mut self, rank, row);
                rows.swap(rank, row);
                clear_below(&mut self, modulus, rank, column);
                pivots.push(column);
            }
        }
        Ok((rows, pivots))
    }
}

/// What elimination modulo `p` found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModularReduction {
    pub rank: usize,
    /// The determinant modulo `p` (square matrices only; 0 otherwise).
    pub determinant: u64,
}

fn find_pivot(matrix: &ModularMatrix, start: usize, column: usize) -> Option<usize> {
    let mut found = None;
    for row in start..matrix.rows {
        if found.is_none() && matrix.entries[row * matrix.columns + column] != 0 {
            found = Some(row);
        }
    }
    found
}

fn swap_rows(matrix: &mut ModularMatrix, first: usize, second: usize) {
    for column in 0..matrix.columns {
        matrix.entries.swap(
            first * matrix.columns + column,
            second * matrix.columns + column,
        );
    }
}

/// `row ← row − factor · source`, from column `start` on.
fn subtract_row(
    matrix: &mut ModularMatrix,
    modulus: &Modulus,
    row: usize,
    source: usize,
    factor: u64,
    start: usize,
) {
    let width = matrix.columns;
    for column in start..width {
        let term = modulus.multiply(matrix.entries[source * width + column], factor);
        let value = modulus.subtract(matrix.entries[row * width + column], term);
        matrix.entries[row * width + column] = value;
    }
}

/// Clears `column` below `pivot_row`.
fn clear_below(matrix: &mut ModularMatrix, modulus: &Modulus, pivot_row: usize, column: usize) {
    let width = matrix.columns;
    let pivot = matrix.entries[pivot_row * width + column];
    let inverse = modulus.inverse(pivot).unwrap_or(0);
    for row in pivot_row + 1..matrix.rows {
        let entry = matrix.entries[row * width + column];
        if entry != 0 {
            let factor = modulus.multiply(entry, inverse);
            subtract_row(matrix, modulus, row, pivot_row, factor, column);
        }
    }
}

/// Rank and determinant modulo the prime `modulus`.
pub fn reduce(matrix: &ModularMatrix, modulus: &Modulus) -> ModularReduction {
    let mut work = matrix.clone();
    let mut rank = 0;
    let mut determinant = 1;
    for column in 0..work.columns {
        let found = if rank < work.rows {
            find_pivot(&work, rank, column)
        } else {
            None
        };
        match found {
            Some(row) => {
                if row != rank {
                    swap_rows(&mut work, rank, row);
                    determinant = modulus.negate(determinant);
                }
                determinant =
                    modulus.multiply(determinant, work.entries[rank * work.columns + column]);
                clear_below(&mut work, modulus, rank, column);
                rank += 1;
            }
            None => determinant = 0,
        }
    }
    if work.rows != work.columns || rank < work.rows {
        determinant = 0;
    }
    ModularReduction { rank, determinant }
}

/// Rank only, taking ownership of the image and checking for interruption
/// between elimination steps.
pub(super) fn rank(
    mut matrix: ModularMatrix,
    modulus: &Modulus,
    run: &Run,
) -> Result<usize, Interrupt> {
    let mut rank = 0;
    for column in 0..matrix.columns {
        run.check()?;
        if let Some(row) = find_pivot(&matrix, rank, column) {
            if row != rank {
                swap_rows(&mut matrix, rank, row);
            }
            clear_below(&mut matrix, modulus, rank, column);
            rank += 1;
            if rank == matrix.rows {
                break;
            }
        }
    }
    Ok(rank)
}
