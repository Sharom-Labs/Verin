//! `matrix_add`, `matrix_multiply`, and `trace`: entries built by
//! construction (not expanded).

use cedar_kernel::{Ctx, Error, ErrorKind, Expr, Value};

use super::{expression, matrix_argument, not_square};
use crate::matrix::{build, read_dense, split_guards, with_guards};
use crate::symbolic::sum;

pub(crate) fn matrix_add_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (left, mut guards) = matrix_argument(ctx, "matrix_add", arguments, 0)?;
    let (right, right_guards) = matrix_argument(ctx, "matrix_add", arguments, 1)?;
    guards.extend(right_guards);
    if (left.rows, left.columns) != (right.rows, right.columns) {
        return Err(Error::new(
            ErrorKind::ShapeMismatch,
            format!(
                "matrices of shapes {} × {} and {} × {} cannot be added",
                left.rows, left.columns, right.rows, right.columns
            ),
        ));
    }
    let mut entries = Vec::with_capacity(left.entries.len());
    for (a, b) in left.entries.iter().zip(&right.entries) {
        entries.push(ctx.add(*a, *b)?);
    }
    let result = build(ctx, left.rows, left.columns, &entries)?;
    Ok(Value::Expr(with_guards(ctx, result, &guards)?))
}

/// Whether `e` is matrix-valued, by its facts.
fn is_matrix(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(ctx.facts(e)?.domain.shape.is_some())
}

pub(crate) fn matrix_multiply_operation(
    ctx: &Ctx<'_>,
    arguments: &[Value],
) -> Result<Value, Error> {
    let left = ctx.force(expression("matrix_multiply", arguments, 0)?)?;
    let right = ctx.force(expression("matrix_multiply", arguments, 1)?)?;
    let (left_value, mut guards) = split_guards(ctx, left)?;
    let (right_value, right_guards) = split_guards(ctx, right)?;
    guards.extend(right_guards);
    let result = match (is_matrix(ctx, left_value)?, is_matrix(ctx, right_value)?) {
        (true, true) => product(ctx, left_value, right_value)?,
        (true, false) => scale(ctx, left_value, right_value, false)?,
        (false, true) => scale(ctx, right_value, left_value, true)?,
        (false, false) => ctx.multiply(left_value, right_value)?,
    };
    Ok(Value::Expr(with_guards(ctx, result, &guards)?))
}

fn scale(ctx: &Ctx<'_>, matrix: Expr, scalar: Expr, scalar_first: bool) -> Result<Expr, Error> {
    let dense = read_dense(ctx, "matrix_multiply", matrix)?;
    let mut entries = Vec::with_capacity(dense.entries.len());
    for &entry in &dense.entries {
        entries.push(if scalar_first {
            ctx.multiply(scalar, entry)?
        } else {
            ctx.multiply(entry, scalar)?
        });
    }
    build(ctx, dense.rows, dense.columns, &entries)
}

fn product(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<Expr, Error> {
    let left = read_dense(ctx, "matrix_multiply", left)?;
    let right = read_dense(ctx, "matrix_multiply", right)?;
    if left.columns != right.rows {
        return Err(Error::new(
            ErrorKind::ShapeMismatch,
            format!(
                "a {} × {} matrix cannot multiply a {} × {} matrix: the first's columns must match the second's rows",
                left.rows, left.columns, right.rows, right.columns
            ),
        ));
    }
    let mut entries = Vec::with_capacity(left.rows * right.columns);
    let mut terms = Vec::with_capacity(left.columns);
    for row in 0..left.rows {
        ctx.check()?;
        for column in 0..right.columns {
            terms.clear();
            for k in 0..left.columns {
                terms.push(ctx.multiply(left.entry(row, k), right.entry(k, column))?);
            }
            entries.push(sum(ctx, &terms)?);
        }
    }
    build(ctx, left.rows, right.columns, &entries)
}

pub(crate) fn trace_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (dense, guards) = matrix_argument(ctx, "trace", arguments, 0)?;
    if !dense.is_square() {
        return Err(not_square("trace", &dense));
    }
    let diagonal: Vec<Expr> = (0..dense.rows).map(|i| dense.entry(i, i)).collect();
    let result = sum(ctx, &diagonal)?;
    Ok(Value::Expr(with_guards(ctx, result, &guards)?))
}
