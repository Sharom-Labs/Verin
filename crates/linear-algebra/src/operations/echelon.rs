//! `echelon_form`, `row_space`, and `column_space`.
//!
//! In the entry domain the echelon form is fraction-free (Bareiss below
//! the pivots: polynomial entries, guarded by its pivots); elsewhere it is
//! the reduced row echelon form, which is also an echelon form. The row
//! space is the echelon form's nonzero rows (`1 × n` matrices), and the
//! column space the input's columns at the pivot columns (`n × 1`).

use cedar_kernel::{Ctx, Error, Expr, Value};

use super::reduction::reduce;
use super::{expression, matrix_argument};
use crate::matrix::{Dense, build, with_guards};

/// An echelon form of a matrix with everything the three operations need.
struct Form {
    entries: Vec<Expr>,
    pivots: Vec<usize>,
    /// Where the form is row-equivalent to the input.
    guards: Vec<Expr>,
    /// Where the pivot columns of the input are independent.
    column_guards: Vec<Expr>,
}

fn form(ctx: &Ctx<'_>, dense: &Dense) -> Result<Form, Error> {
    if let Some(echelon) = crate::domain::echelon::echelon(ctx, dense)? {
        return Ok(Form {
            entries: echelon.entries,
            pivots: echelon.pivots,
            guards: echelon.guards,
            column_guards: echelon.last_guard.into_iter().collect(),
        });
    }
    let reduced = reduce(ctx, dense, false)?;
    let matrix = reduced.reduced(ctx)?;
    let read = crate::matrix::read_dense(ctx, "echelon_form", matrix)?;
    let guards = reduced.guards().to_vec();
    Ok(Form {
        entries: read.entries,
        pivots: reduced.pivots().to_vec(),
        column_guards: guards.clone(),
        guards,
    })
}

pub(crate) fn echelon_form_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (dense, mut guards) = matrix_argument(ctx, "echelon_form", arguments, 0)?;
    let form = form(ctx, &dense)?;
    guards.extend(form.guards);
    let result = build(ctx, dense.rows, dense.columns, &form.entries)?;
    let output = Value::Expr(with_guards(ctx, result, &guards)?);
    let matrix = expression("echelon_form", arguments, 0)?;
    crate::certificates::record(
        ctx,
        "echelon_form",
        arguments,
        &output,
        "echelon_form",
        || Ok(vec![matrix, result]),
    )?;
    Ok(output)
}

pub(crate) fn row_space_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (dense, mut guards) = matrix_argument(ctx, "row_space", arguments, 0)?;
    let form = form(ctx, &dense)?;
    guards.extend(form.guards);
    let columns = dense.columns;
    let mut vectors = Vec::with_capacity(form.pivots.len());
    for row in 0..form.pivots.len() {
        let entries = &form.entries[row * columns..(row + 1) * columns];
        vectors.push(with_guards(ctx, build(ctx, 1, columns, entries)?, &guards)?);
    }
    basis_output(ctx, "row_space", arguments, vectors)
}

pub(crate) fn column_space_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (dense, mut guards) = matrix_argument(ctx, "column_space", arguments, 0)?;
    let form = form(ctx, &dense)?;
    guards.extend(form.column_guards);
    let mut vectors = Vec::with_capacity(form.pivots.len());
    for &pivot in &form.pivots {
        let column: Vec<Expr> = (0..dense.rows).map(|row| dense.entry(row, pivot)).collect();
        vectors.push(with_guards(
            ctx,
            build(ctx, dense.rows, 1, &column)?,
            &guards,
        )?);
    }
    basis_output(ctx, "column_space", arguments, vectors)
}

/// The list of basis vectors, recorded with a certificate of the
/// operation's own kind: `[matrix, vector...]`.
fn basis_output(
    ctx: &Ctx<'_>,
    operation: &str,
    arguments: &[Value],
    vectors: Vec<Expr>,
) -> Result<Value, Error> {
    let output = Value::List(vectors.iter().map(|&v| Value::Expr(v)).collect());
    let matrix = expression(operation, arguments, 0)?;
    crate::certificates::record(ctx, operation, arguments, &output, operation, || {
        let mut payload = vec![matrix];
        payload.extend_from_slice(&vectors);
        Ok(payload)
    })?;
    Ok(output)
}
