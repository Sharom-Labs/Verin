//! Fraction-free row echelon form over the entry domain: Bareiss
//! elimination below each pivot only, so every entry stays a polynomial
//! (a minor of the input with its rows cleared of denominators) and no
//! quotient is ever written.
//!
//! Each step multiplies rows by the pivot and divides exactly by the step
//! before's, so the form is row-equivalent to the input exactly where
//! every pivot `D_1, ..., D_r` is nonzero: those are the guards (pivots
//! that are numbers need none). The input's columns at the pivot columns
//! span its column space wherever the last pivot `D_r` (a minor in those
//! columns) is nonzero.

use cedar_kernel::{Ctx, Error, Expr, Integer};

use super::elimination::eliminate;
use super::{Reach, read_matrix};
use crate::matrix::Dense;
use crate::symbolic::nonzero_condition;

/// A row echelon form and what it needs.
pub(crate) struct Echelon {
    /// Row-major, the input's shape.
    pub(crate) entries: Vec<Expr>,
    pub(crate) pivots: Vec<usize>,
    /// `D_k ≠ 0` for every pivot with symbols.
    pub(crate) guards: Vec<Expr>,
    /// `D_r ≠ 0` for the last pivot, if it has symbols.
    pub(crate) last_guard: Option<Expr>,
}

/// The fraction-free row echelon form, or `None` outside the domain.
pub(crate) fn echelon(ctx: &Ctx<'_>, dense: &Dense) -> Result<Option<Echelon>, Error> {
    let (rows, columns) = (dense.rows, dense.columns);
    let Some(read) = read_matrix(ctx, rows, columns, &dense.entries, Reach::Minors)? else {
        return Ok(None);
    };
    let (domain, entries, _) = read.by_rows(ctx)?;
    let mut domain = domain;
    let elimination = eliminate(
        &mut domain.arithmetic,
        rows,
        columns,
        entries,
        columns,
        false,
    )?;
    let mut written = Vec::with_capacity(rows * columns);
    for entry in &elimination.entries {
        written.push(domain.expression(ctx, entry, &Integer::ONE)?);
    }
    let mut guards = Vec::new();
    let mut last_guard = None;
    for pivot in &elimination.pivot_values {
        last_guard = nonzero_condition(ctx, domain.expression(ctx, pivot, &Integer::ONE)?)?;
        guards.extend(last_guard);
    }
    Ok(Some(Echelon {
        entries: written,
        pivots: elimination.pivots,
        guards,
        last_guard,
    }))
}
