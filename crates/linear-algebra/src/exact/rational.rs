//! Gauss-Jordan elimination over the rationals: reduced row echelon form
//! with pivots and, on request, the transformation `T` with `T·A = R`.
//!
//! Verification candidate, written in the Aeneas style: monomorphic, simple
//! loops, every inner loop in its own helper with no early exit, at most one
//! fallible loop per function.

use verin_execution::{Run, map_in_order};
use verin_kernel::{Error, Integer, Rational};

pub(crate) mod characteristic;
pub(crate) mod modular_reduction;
mod small_solution;

/// A dense matrix of rationals, row-major.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RationalMatrix {
    pub rows: usize,
    pub columns: usize,
    pub entries: Vec<Rational>,
}

impl RationalMatrix {
    pub fn zeros(rows: usize, columns: usize) -> RationalMatrix {
        let mut entries = Vec::with_capacity(rows * columns);
        entries.resize(rows * columns, Rational::ZERO);
        RationalMatrix {
            rows,
            columns,
            entries,
        }
    }

    pub fn identity(size: usize) -> RationalMatrix {
        let mut matrix = RationalMatrix::zeros(size, size);
        for index in 0..size {
            matrix.entries[index * size + index] = Rational::ONE;
        }
        matrix
    }

    pub(crate) fn is_symmetric(&self) -> bool {
        self.rows == self.columns
            && (0..self.rows).all(|i| (0..i).all(|j| self.get(i, j) == self.get(j, i)))
    }

    pub fn get(&self, row: usize, column: usize) -> &Rational {
        &self.entries[row * self.columns + column]
    }

    pub fn set(&mut self, row: usize, column: usize, value: Rational) {
        self.entries[row * self.columns + column] = value;
    }

    /// `self · other`; the caller checks that the shapes fit.
    pub fn multiply(&self, other: &RationalMatrix, run: &Run) -> Result<RationalMatrix, Error> {
        let mut product = RationalMatrix::zeros(self.rows, other.columns);
        let columns = other.columns;
        for (index, entry) in product.entries.iter_mut().enumerate() {
            *entry = dot(self, index / columns, other, index % columns, run)?;
        }
        Ok(product)
    }
}

/// Row `row` of `left` times column `column` of `right`.
fn dot(
    left: &RationalMatrix,
    row: usize,
    right: &RationalMatrix,
    column: usize,
    run: &Run,
) -> Result<Rational, Error> {
    let mut sum = Rational::ZERO;
    for k in 0..left.columns {
        let term = left.get(row, k).multiply(right.get(k, column), run)?;
        sum = sum.add(&term, run)?;
    }
    Ok(sum)
}

/// The reduced row echelon form `R` of a matrix, its pivot columns, and
/// (if asked for) `T` with `T·A = R`, a product of elementary matrices and
/// so invertible.
#[derive(Clone, Debug)]
pub struct Reduction {
    pub reduced: RationalMatrix,
    pub pivots: Vec<usize>,
    pub transform: Option<RationalMatrix>,
}

/// The first row at or below `start` with a nonzero entry in `column`.
fn find_pivot(matrix: &RationalMatrix, start: usize, column: usize) -> Option<usize> {
    let mut found = None;
    for row in start..matrix.rows {
        if found.is_none() && !matrix.get(row, column).is_zero() {
            found = Some(row);
        }
    }
    found
}

fn swap_rows(matrix: &mut RationalMatrix, first: usize, second: usize) {
    for column in 0..matrix.columns {
        matrix.entries.swap(
            first * matrix.columns + column,
            second * matrix.columns + column,
        );
    }
}

fn scale_row(
    matrix: &mut RationalMatrix,
    row: usize,
    factor: &Rational,
    run: &Run,
) -> Result<(), Error> {
    for column in 0..matrix.columns {
        let value = matrix.get(row, column).multiply(factor, run)?;
        matrix.set(row, column, value);
    }
    Ok(())
}

/// `row ← row − factor · source`.
fn subtract_row(
    matrix: &mut RationalMatrix,
    row: usize,
    source: usize,
    factor: &Rational,
    run: &Run,
) -> Result<(), Error> {
    for column in 0..matrix.columns {
        let term = matrix.get(source, column).multiply(factor, run)?;
        let value = matrix.get(row, column).subtract(&term, run)?;
        matrix.set(row, column, value);
    }
    Ok(())
}

/// Clears `column` in every row but `pivot_row` (whose pivot is 1), in
/// both the matrix and the transform.
fn clear_column(
    matrix: &mut RationalMatrix,
    transform: &mut Option<RationalMatrix>,
    pivot_row: usize,
    column: usize,
    run: &Run,
) -> Result<(), Error> {
    for row in 0..matrix.rows {
        let factor = matrix.get(row, column).clone();
        if row != pivot_row && !factor.is_zero() {
            run.check()?;
            subtract_row(matrix, row, pivot_row, &factor, run)?;
            if let Some(transform) = transform.as_mut() {
                subtract_row(transform, row, pivot_row, &factor, run)?;
            }
        }
    }
    Ok(())
}

/// Gauss-Jordan elimination: the reduced row echelon form, with the
/// transform if `with_transform`.
pub fn row_reduce(
    matrix: &RationalMatrix,
    with_transform: bool,
    run: &Run,
) -> Result<Reduction, Error> {
    let mut reduced = matrix.clone();
    let mut transform = with_transform.then(|| RationalMatrix::identity(matrix.rows));
    let mut pivots = Vec::new();
    let mut row = 0;
    for column in 0..matrix.columns {
        if row < matrix.rows
            && let Some(found) = find_pivot(&reduced, row, column)
        {
            swap_rows(&mut reduced, row, found);
            if let Some(transform) = transform.as_mut() {
                swap_rows(transform, row, found);
            }
            let inverse = reduced.get(row, column).reciprocal()?;
            scale_row(&mut reduced, row, &inverse, run)?;
            if let Some(transform) = transform.as_mut() {
                scale_row(transform, row, &inverse, run)?;
            }
            clear_column(&mut reduced, &mut transform, row, column, run)?;
            pivots.push(column);
            row += 1;
        }
    }
    Ok(Reduction {
        reduced,
        pivots,
        transform,
    })
}

/// Dense inverse crossover is 4; keep margin for sparse or easy pivots.
pub const MULTIMODULAR_INVERSE_MINIMUM_SIZE: usize = 6;
/// Dense square solve crossover is 4 (two right-hand sides).
pub const MULTIMODULAR_SOLVE_MINIMUM_SIZE: usize = 6;
/// Dense deficient rank is cheaper modulo primes even below this size;
/// keep the existing small full-rank path, and use modular rank from here.
pub const MULTIMODULAR_RANK_MINIMUM_SIZE: usize = 6;

/// The inverse of a square matrix, or `None` if it is singular.
pub fn inverse(matrix: &RationalMatrix, run: &Run) -> Result<Option<RationalMatrix>, Error> {
    if matrix.rows == matrix.columns && matrix.rows >= MULTIMODULAR_INVERSE_MINIMUM_SIZE {
        return inverse_multimodular(matrix, run);
    }
    let reduction = row_reduce(matrix, true, run)?;
    if reduction.pivots.len() < matrix.rows {
        return Ok(None);
    }
    Ok(reduction.transform)
}

/// After row clearing A becomes S·A. The inverse of A is the inverse
/// of S·A with column j multiplied by the j-th diagonal entry of S.
fn inverse_multimodular(
    matrix: &RationalMatrix,
    run: &Run,
) -> Result<Option<RationalMatrix>, Error> {
    let size = matrix.rows;
    let mut integers = Vec::with_capacity(matrix.entries.len());
    let mut scales = Vec::with_capacity(size);
    for row in 0..size {
        run.check()?;
        let scale = row_denominator(matrix, row, run)?;
        scale_integer_row(matrix, row, &scale, &mut integers, run)?;
        scales.push(scale);
    }
    let Some((numerators, det)) = super::multimodular::inverse(size, &integers, run)? else {
        return Ok(None);
    };
    const BATCH: usize = 32;
    let apply_scale = |index: usize, numerator: Integer| -> Result<Integer, Error> {
        let scale = &scales[index % size];
        if *scale == Integer::ONE {
            Ok(numerator)
        } else {
            Ok(numerator.multiply(scale, run)?)
        }
    };
    let work = (numerators.len() as u64).saturating_mul(det.bit_length());
    let entries = if run.threads() > 1 && work >= 1 << 18 {
        let chunks: Vec<_> = numerators.chunks(BATCH).collect();
        map_in_order(run, &chunks, |i, chunk| -> Result<Vec<Rational>, Error> {
            let scaled = chunk
                .iter()
                .enumerate()
                .map(|(j, value)| apply_scale(i * BATCH + j, value.clone()))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Rational::with_common_denominator(scaled, &det, run)?)
        })?
        .into_iter()
        .flatten()
        .collect()
    } else {
        let mut entries = Vec::with_capacity(numerators.len());
        let mut scaled = numerators
            .into_iter()
            .enumerate()
            .map(|(i, value)| apply_scale(i, value));
        while scaled.len() != 0 {
            let batch = scaled.by_ref().take(BATCH).collect::<Result<Vec<_>, _>>()?;
            entries.extend(Rational::with_common_denominator(batch, &det, run)?);
        }
        entries
    };
    Ok(Some(RationalMatrix {
        rows: size,
        columns: size,
        entries,
    }))
}

/// Solve a square, numbers-only system `A X = B` via modular images.
/// Returns `None` if `A` is singular. The caller checks the shapes.
pub fn solve_multimodular(
    matrix: &RationalMatrix,
    right: &RationalMatrix,
    run: &Run,
) -> Result<Option<RationalMatrix>, Error> {
    run.check()?;
    let (size, width) = (matrix.rows, right.columns);
    let integers = integer_rows(matrix, Some(right), run)?;
    if size >= small_solution::MIN_SIZE
        && width <= 8
        && let Some(image) = small_solution::Image::new(&integers, size, size, size + width, run)?
        && image.pivots.len() == size
        && let Some(coordinates) =
            image.coordinates(&(size..size + width).collect::<Vec<_>>(), run)?
    {
        let mut result = RationalMatrix::zeros(size, width);
        for (column, ratios) in coordinates.into_iter().enumerate() {
            for (row, ratio) in ratios.into_iter().enumerate() {
                result.set(row, column, ratio.rational(run)?);
            }
        }
        return Ok(Some(result));
    }
    let Some((numerators, determinant)) = super::multimodular::solve(size, width, &integers, run)?
    else {
        return Ok(None);
    };
    let work = (numerators.len() as u64).saturating_mul(determinant.bit_length());
    let entries = if run.threads() > 1 && work >= 1 << 18 {
        let chunks: Vec<_> = numerators.chunks(32).collect();
        map_in_order(run, &chunks, |_, chunk| {
            chunk
                .iter()
                .map(|numerator| Rational::new(numerator.clone(), determinant.clone(), run))
                .collect::<Result<Vec<_>, _>>()
        })?
        .into_iter()
        .flatten()
        .collect()
    } else {
        numerators
            .into_iter()
            .map(|numerator| Rational::new(numerator, determinant.clone(), run))
            .collect::<Result<Vec<_>, _>>()?
    };
    Ok(Some(RationalMatrix {
        rows: size,
        columns: width,
        entries,
    }))
}

/// The rank of a numbers-only matrix from modular images.
pub fn rank_multimodular(matrix: &RationalMatrix, run: &Run) -> Result<usize, Error> {
    run.check()?;
    let integers = integer_rows(matrix, None, run)?;
    let (rows, columns) = (matrix.rows, matrix.columns);
    let full = rows.min(columns);
    if full >= small_solution::MIN_SIZE
        && let Some(image) = small_solution::Image::new(&integers, rows, columns, columns, run)?
    {
        let rank = image.pivots.len();
        if rank == full || image.coordinates(&image.free_columns(), run)?.is_some() {
            return Ok(rank);
        }
        // Rank is invariant under transpose and permutations. A shorter
        // basis often gives smaller exact coordinate numerators and
        // denominators, even when the earliest basis could not be lifted.
        let image = image.short_basis(run)?;
        let rank = image.pivots.len();
        if rank == full || image.certifies_span(&image.free_columns(), run)? {
            return Ok(rank);
        }
    }
    super::multimodular::rank(matrix.rows, matrix.columns, &integers, run)
}

/// Clear each row's denominators, including the right side when present.
/// Multiplying a row by a nonzero integer preserves its equations and rank;
/// unlike determinant, neither operation needs the product of the scales.
fn integer_rows(
    matrix: &RationalMatrix,
    right: Option<&RationalMatrix>,
    run: &Run,
) -> Result<Vec<Integer>, Error> {
    let width = right.map_or(0, |right| right.columns);
    let mut integers = Vec::with_capacity(matrix.rows * (matrix.columns + width));
    for row in 0..matrix.rows {
        run.check()?;
        let row_entries = |matrix: &RationalMatrix| {
            let start = row * matrix.columns;
            start..start + matrix.columns
        };
        let left = &matrix.entries[row_entries(matrix)];
        let right = right.map_or(&[][..], |right| &right.entries[row_entries(right)]);
        let row = left.iter().chain(right);
        let mut scale = Integer::ONE;
        for entry in row.clone() {
            let denominator = entry.denominator();
            if denominator != &Integer::ONE && denominator != &scale {
                let common = scale.gcd(denominator, run)?;
                let (part, _) = denominator.divide_floor(&common, run)?;
                scale = scale.multiply(&part, run)?;
            }
        }
        if scale == Integer::ONE {
            integers.extend(row.map(|entry| entry.numerator().clone()));
        } else {
            for entry in row {
                let (factor, _) = scale.divide_floor(entry.denominator(), run)?;
                integers.push(entry.numerator().multiply(&factor, run)?);
            }
        }
    }
    Ok(integers)
}

/// The basis of the null space read off a reduced row echelon form: one
/// vector per free column `f`, with 1 at `f` and `−R[i][f]` at pivot `i`.
pub fn null_space(reduction: &Reduction) -> Vec<Vec<Rational>> {
    let reduced = &reduction.reduced;
    let mut basis = Vec::new();
    for free in 0..reduced.columns {
        if !reduction.pivots.contains(&free) {
            basis.push(null_vector(reduction, free));
        }
    }
    basis
}

fn null_vector(reduction: &Reduction, free: usize) -> Vec<Rational> {
    let reduced = &reduction.reduced;
    let mut vector = Vec::with_capacity(reduced.columns);
    vector.resize(reduced.columns, Rational::ZERO);
    vector[free] = Rational::ONE;
    for (index, &pivot) in reduction.pivots.iter().enumerate() {
        vector[pivot] = reduced.get(index, free).negate();
    }
    vector
}

/// Each row multiplied by the least common multiple of its denominators,
/// as integers, and the product of those multipliers.
pub fn clear_denominators(
    matrix: &RationalMatrix,
    run: &Run,
) -> Result<(Vec<Integer>, Integer), Error> {
    let mut integers = Vec::with_capacity(matrix.entries.len());
    let mut scale = Integer::ONE;
    for row in 0..matrix.rows {
        let multiplier = row_denominator(matrix, row, run)?;
        scale_integer_row(matrix, row, &multiplier, &mut integers, run)?;
        scale = scale.multiply(&multiplier, run)?;
    }
    Ok((integers, scale))
}

fn row_denominator(matrix: &RationalMatrix, row: usize, run: &Run) -> Result<Integer, Error> {
    let mut lcm = Integer::ONE;
    for column in 0..matrix.columns {
        let denominator = matrix.get(row, column).denominator();
        let common = lcm.gcd(denominator, run)?;
        let (part, _) = denominator.divide_floor(&common, run)?;
        lcm = lcm.multiply(&part, run)?;
    }
    Ok(lcm)
}

fn scale_integer_row(
    matrix: &RationalMatrix,
    row: usize,
    multiplier: &Integer,
    into: &mut Vec<Integer>,
    run: &Run,
) -> Result<(), Error> {
    for column in 0..matrix.columns {
        let entry = matrix.get(row, column);
        let (factor, _) = multiplier.divide_floor(entry.denominator(), run)?;
        into.push(entry.numerator().multiply(&factor, run)?);
    }
    Ok(())
}

/// From this size on, integer determinants are computed modulo many primes
/// (in parallel when the run has threads) instead of by Bareiss
/// elimination. Measured 2026-12-17 (`parallel_determinant` in
/// `crates/verin/examples`): the multi-modular method takes fewer
/// instructions and cycles from size 20 to 24 on, for single-digit and
/// 64-bit entries alike, and below that more cycles (its 128-bit
/// remainders run at a lower IPC).
pub const MULTIMODULAR_MINIMUM_SIZE: usize = 24;

/// The determinant of a square rational matrix: rows cleared of
/// denominators, then fraction-free elimination over the integers (the
/// multi-modular method for large matrices).
pub fn determinant(matrix: &RationalMatrix, run: &Run) -> Result<Rational, Error> {
    let (integers, scale) = clear_denominators(matrix, run)?;
    // Row denominator clearing inflates the entries when scales are
    // substantial, moving the Bareiss/CRT crossover earlier.
    let scaled = matrix.rows >= 20 && scale.bit_length() > matrix.rows as u64;
    let integer = if scaled || matrix.rows >= MULTIMODULAR_MINIMUM_SIZE {
        super::multimodular::determinant(matrix.rows, &integers, run)?
    } else {
        super::integer::determinant(matrix.rows, integers, run)?
    };
    Ok(Rational::new(integer, scale, run)?)
}
