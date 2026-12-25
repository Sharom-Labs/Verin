//! Gauss-Jordan elimination over rational functions in the entries'
//! symbols. Every entry is kept in lowest terms (`cancel`); a pivot is any
//! entry that is not identically zero, preferring nonzero numbers. The
//! result is the reduced row echelon form over the field of rational
//! functions; it is the form for particular values exactly where every
//! symbolic pivot is nonzero, so those conditions (and any `cancel`
//! attached) are returned as guards.

use verin_kernel::{Ctx, Error, Expr};

use super::{cancel, divide, integer, is_number, is_zero, nonzero_condition, subtract};

pub(crate) struct SymbolicReduction {
    pub(crate) rows: usize,
    pub(crate) columns: usize,
    pub(crate) reduced: Vec<Expr>,
    pub(crate) pivots: Vec<usize>,
    pub(crate) guards: Vec<Expr>,
}

struct Work<'c, 'w> {
    ctx: &'c Ctx<'w>,
    columns: usize,
    entries: Vec<Expr>,
    guards: Vec<Expr>,
}

impl Work<'_, '_> {
    fn at(&self, row: usize, column: usize) -> Expr {
        self.entries[row * self.columns + column]
    }

    fn normalize(&mut self, e: Expr) -> Result<Expr, Error> {
        let (value, guards) = cancel(self.ctx, e)?;
        self.guards.extend(guards);
        if crate::operations::inverse::determinant_is_zero(self.ctx, value)? {
            integer(self.ctx, 0)
        } else {
            Ok(value)
        }
    }

    fn swap_rows(&mut self, first: usize, second: usize) {
        for column in 0..self.columns {
            self.entries.swap(
                first * self.columns + column,
                second * self.columns + column,
            );
        }
    }
}

/// Reduces `entries` (row-major, every entry already in lowest terms or a
/// polynomial).
pub(crate) fn row_reduce(
    ctx: &Ctx<'_>,
    rows: usize,
    columns: usize,
    entries: &[Expr],
) -> Result<SymbolicReduction, Error> {
    let mut work = Work {
        ctx,
        columns,
        entries: Vec::with_capacity(entries.len()),
        guards: Vec::new(),
    };
    for &entry in entries {
        let value = work.normalize(entry)?;
        work.entries.push(value);
    }
    let mut pivots = Vec::new();
    let mut row = 0;
    for column in 0..columns {
        if row >= rows {
            break;
        }
        ctx.check()?;
        let Some(found) = choose_pivot(&work, row, rows, column)? else {
            continue;
        };
        work.swap_rows(row, found);
        let pivot = work.at(row, column);
        work.guards.extend(nonzero_condition(ctx, pivot)?);
        for other in 0..columns {
            let value = if other == column {
                integer(ctx, 1)?
            } else {
                let quotient = divide(ctx, work.at(row, other), pivot)?;
                work.normalize(quotient)?
            };
            work.entries[row * columns + other] = value;
        }
        for target in 0..rows {
            let factor = work.at(target, column);
            if target == row || is_zero(ctx, factor)? {
                continue;
            }
            for other in 0..columns {
                let value = if other == column {
                    integer(ctx, 0)?
                } else {
                    let term = ctx.multiply(factor, work.at(row, other))?;
                    let difference = subtract(ctx, work.at(target, other), term)?;
                    work.normalize(difference)?
                };
                work.entries[target * columns + other] = value;
            }
        }
        pivots.push(column);
        row += 1;
    }
    Ok(SymbolicReduction {
        rows,
        columns,
        reduced: work.entries,
        pivots,
        guards: work.guards,
    })
}

/// A row at or below `start` whose entry in `column` is not identically
/// zero: a nonzero number if there is one, else the first.
fn choose_pivot(
    work: &Work<'_, '_>,
    start: usize,
    rows: usize,
    column: usize,
) -> Result<Option<usize>, Error> {
    let mut first = None;
    for row in start..rows {
        let entry = work.at(row, column);
        if is_zero(work.ctx, entry)? {
            continue;
        }
        if is_number(work.ctx, entry)? {
            return Ok(Some(row));
        }
        if first.is_none() {
            first = Some(row);
        }
    }
    Ok(first)
}

impl SymbolicReduction {
    pub(crate) fn at(&self, row: usize, column: usize) -> Expr {
        self.reduced[row * self.columns + column]
    }
}
