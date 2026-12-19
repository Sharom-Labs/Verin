//! Fraction-free elimination (Bareiss) over the entry domain.
//!
//! Step `k` replaces each entry `e` of a non-pivot row by
//! `(pivot·e − left·above) / previous`, with `previous` the step before's
//! pivot; by Sylvester's identity every entry is then a minor of the
//! input, so each division is exact and entries never grow beyond a minor.
//! Below the pivots only, this is Bareiss's determinant; on every row it
//! is fraction-free Gauss-Jordan, which ends with each pivot row's pivot
//! equal to the last pivot `D`, so the reduced row echelon form is the
//! result divided by `D`.

use verin_kernel::Error;

use super::polynomial::{Arithmetic, Polynomial};

pub(crate) struct Elimination {
    pub(crate) rows: usize,
    pub(crate) columns: usize,
    pub(crate) entries: Vec<Polynomial>,
    /// The pivot columns, in order.
    pub(crate) pivots: Vec<usize>,
    /// The pivot of each step (the leading minors `D_1, D_2, ...`).
    pub(crate) pivot_values: Vec<Polynomial>,
    /// Whether an odd number of row swaps happened.
    pub(crate) negated: bool,
}

impl Elimination {
    pub(crate) fn at(&self, row: usize, column: usize) -> &Polynomial {
        &self.entries[row * self.columns + column]
    }

    /// The last pivot (`1` before any step).
    pub(crate) fn last_pivot(&self) -> Polynomial {
        self.pivot_values
            .last()
            .cloned()
            .unwrap_or_else(Polynomial::one)
    }
}

/// Eliminates `entries` (`rows × columns`, row-major), pivoting only in
/// columns below `pivot_limit`; every row if `every_row` (Gauss-Jordan),
/// else only the rows below each pivot (Bareiss).
pub(crate) fn eliminate(
    arithmetic: &mut Arithmetic<'_>,
    rows: usize,
    columns: usize,
    entries: Vec<Polynomial>,
    pivot_limit: usize,
    every_row: bool,
) -> Result<Elimination, Error> {
    let mut result = Elimination {
        rows,
        columns,
        entries,
        pivots: Vec::new(),
        pivot_values: Vec::new(),
        negated: false,
    };
    let mut previous = Polynomial::one();
    let mut row = 0;
    for column in 0..pivot_limit.min(columns) {
        if row >= rows {
            break;
        }
        arithmetic.run.check()?;
        let Some(found) = choose_pivot(arithmetic, &result, row, column, &previous)? else {
            continue;
        };
        if found != row {
            for other in 0..columns {
                result
                    .entries
                    .swap(row * columns + other, found * columns + other);
            }
            result.negated = !result.negated;
        }
        let pivot = result.at(row, column).clone();
        let start = if every_row { 0 } else { row + 1 };
        for target in start..rows {
            if target == row {
                continue;
            }
            arithmetic.run.check()?;
            update_row(
                arithmetic,
                &mut result,
                target,
                row,
                column,
                &pivot,
                &previous,
                every_row,
            )?;
        }
        result.pivots.push(column);
        result.pivot_values.push(pivot.clone());
        previous = pivot;
        row += 1;
    }
    Ok(result)
}

/// Row `target` ← `(pivot·target − target[column]·row) / previous`.
#[allow(clippy::too_many_arguments)]
fn update_row(
    arithmetic: &mut Arithmetic<'_>,
    result: &mut Elimination,
    target: usize,
    row: usize,
    column: usize,
    pivot: &Polynomial,
    previous: &Polynomial,
    every_row: bool,
) -> Result<(), Error> {
    let columns = result.columns;
    let factor = result.at(target, column).clone();
    let same = pivot == previous;
    // When every earlier column has a pivot, those columns form a block
    // of `previous * I` above this row, and are zero from this row down.
    // The pivot row contributes nothing there, so the update is just to
    // replace its diagonal entry with `pivot`, without expanding a product
    // and dividing it back out. With free columns interleaved, keep the
    // general update instead.
    let first = if every_row && result.pivots.len() != column {
        0
    } else {
        if every_row && target < row && !same {
            result.entries[target * columns + target] = pivot.clone();
        }
        column
    };
    for other in first..columns {
        let index = target * columns + other;
        if other == column {
            result.entries[index] = Polynomial::zero();
            continue;
        }
        let above = &result.entries[row * columns + other];
        let entry = &result.entries[index];
        if factor.is_zero() || above.is_zero() {
            if entry.is_zero() || same {
                continue;
            }
            let product = arithmetic.multiply(pivot, entry)?;
            let value = arithmetic
                .divide_exact(&product, previous)?
                .ok_or_else(not_exact)?;
            result.entries[index] = value;
            continue;
        }
        let value = arithmetic.cross(pivot, entry, &factor, above, previous)?;
        result.entries[index] = value;
    }
    Ok(())
}

fn not_exact() -> Error {
    Error::new(
        verin_kernel::ErrorKind::Internal,
        "a fraction-free elimination step did not divide exactly; please report this bug",
    )
}

/// A row at or below `start` whose entry in `column` is nonzero: one whose
/// Gauss-Jordan value (the entry over `previous`) is a number if there is
/// one, else the first.
fn choose_pivot(
    arithmetic: &mut Arithmetic<'_>,
    result: &Elimination,
    start: usize,
    column: usize,
    previous: &Polynomial,
) -> Result<Option<usize>, Error> {
    let mut first = None;
    for row in start..result.rows {
        let entry = result.at(row, column);
        if entry.is_zero() {
            continue;
        }
        if is_constant_multiple(arithmetic, entry, previous)? {
            return Ok(Some(row));
        }
        if first.is_none() {
            first = Some(row);
        }
    }
    Ok(first)
}

/// Whether `entry = c · base` for a number `c` (`base` nonzero).
pub(crate) fn is_constant_multiple(
    arithmetic: &mut Arithmetic<'_>,
    entry: &Polynomial,
    base: &Polynomial,
) -> Result<bool, Error> {
    if entry.terms.len() != base.terms.len()
        || entry.terms.iter().zip(&base.terms).any(|(a, b)| a.0 != b.0)
    {
        return Ok(false);
    }
    if base.terms.len() == 1 {
        return Ok(true);
    }
    let run = arithmetic.run;
    let (lead_entry, lead_base) = (&entry.terms[0].1, &base.terms[0].1);
    for ((_, a), (_, b)) in entry.terms.iter().zip(&base.terms) {
        if a.multiply(lead_base, run)? != b.multiply(lead_entry, run)? {
            return Ok(false);
        }
    }
    Ok(true)
}
