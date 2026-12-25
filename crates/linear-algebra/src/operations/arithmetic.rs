//! `matrix_add`, `matrix_multiply`, and `trace`: entries built by
//! construction (not expanded).

use verin_kernel::{Ctx, Error, ErrorKind, Expr, NodeView, Rational, Value};

use super::{expression, matrix_argument, not_square, rational_expression};
use crate::matrix::{build, read_dense, split_guards, with_guards};
use crate::symbolic::sum;

pub(crate) fn matrix_add_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    if let Some(v) = crate::deferred::shortcut(ctx, "matrix_add", arguments)? {
        return Ok(Value::Expr(v));
    }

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
        entries.push(match (number(ctx, *a)?, number(ctx, *b)?) {
            (Some(a), Some(b)) => rational_expression(ctx, &a.add(&b, ctx.run())?)?,
            _ => ctx.add(*a, *b)?,
        });
    }
    let result = build(ctx, left.rows, left.columns, &entries)?;
    Ok(Value::Expr(with_guards(ctx, result, &guards)?))
}

/// The entry as a rational, if it is a number.
fn number(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => Some(Rational::from_integer(value.clone())),
        NodeView::Rational(value) => Some(value.clone()),
        _ => None,
    })
}

fn axis_count(ctx: &Ctx<'_>, e: Expr) -> Result<Option<usize>, Error> {
    Ok(ctx
        .facts(e)?
        .domain
        .shape
        .as_ref()
        .map(|shape| shape.0.len()))
}

pub(crate) fn matrix_multiply_operation(
    ctx: &Ctx<'_>,
    arguments: &[Value],
) -> Result<Value, Error> {
    if let Some(v) = crate::deferred::shortcut(ctx, "matrix_multiply", arguments)? {
        return Ok(Value::Expr(v));
    }

    let left = ctx.force(expression("matrix_multiply", arguments, 0)?)?;
    let right = ctx.force(expression("matrix_multiply", arguments, 1)?)?;
    let (left_value, mut guards) = split_guards(ctx, left)?;
    let (right_value, right_guards) = split_guards(ctx, right)?;
    guards.extend(right_guards);
    let result = match (axis_count(ctx, left_value)?, axis_count(ctx, right_value)?) {
        (Some(2), Some(1)) => {
            let (components, component_guards) = crate::geometry::vector_entries(ctx, right_value)?
                .ok_or_else(|| {
                    super::invalid(
                        "other",
                        "multiply a matrix by a Vector, not a point or covector",
                    )
                })?;
            guards.extend(component_guards);
            let left = read_dense(ctx, "matrix_multiply", left_value)?;
            let entries = product_entries(ctx, &left, &components, components.len(), 1)?;
            crate::geometry::vector(ctx, &entries)?
        }
        (Some(_), Some(_)) => product(ctx, left_value, right_value)?,
        (Some(_), None) => scale(ctx, left_value, right_value, false)?,
        (None, Some(_)) => scale(ctx, right_value, left_value, true)?,
        (None, None) => ctx.multiply(left_value, right_value)?,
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
    let entries = product_entries(ctx, &left, &right.entries, right.rows, right.columns)?;
    build(ctx, left.rows, right.columns, &entries)
}

fn product_entries(
    ctx: &Ctx<'_>,
    left: &crate::matrix::Dense,
    right: &[Expr],
    right_rows: usize,
    right_columns: usize,
) -> Result<Vec<Expr>, Error> {
    if left.columns != right_rows {
        return Err(Error::new(
            ErrorKind::ShapeMismatch,
            format!(
                "a {} × {} matrix cannot multiply a {} × {} matrix: the first's columns must match the second's rows",
                left.rows, left.columns, right_rows, right_columns
            ),
        ));
    }
    // Numbers are read once; products and sums of numbers are computed
    // directly, and only terms with symbols go through construction (whose
    // canonical sum collects the numbers the same way).
    let read = |entries: &[Expr]| -> Result<Vec<Option<Rational>>, Error> {
        entries.iter().map(|&e| number(ctx, e)).collect()
    };
    let (left_numbers, right_numbers) = (read(&left.entries)?, read(right)?);
    let mut entries = Vec::with_capacity(left.rows * right_columns);
    let mut terms = Vec::with_capacity(left.columns + 1);
    let run = ctx.run();
    for row in 0..left.rows {
        ctx.check()?;
        for column in 0..right_columns {
            terms.clear();
            let mut constant = Rational::ZERO;
            for k in 0..left.columns {
                let (a, b) = (row * left.columns + k, k * right_columns + column);
                match (&left_numbers[a], &right_numbers[b]) {
                    (Some(x), Some(y)) => {
                        let term = x.multiply(y, run)?;
                        constant = if constant.is_zero() {
                            term
                        } else {
                            constant.add(&term, run)?
                        };
                    }
                    _ => terms.push(ctx.multiply(left.entries[a], right[b])?),
                }
            }
            if terms.is_empty() || !constant.is_zero() {
                terms.push(rational_expression(ctx, &constant)?);
            }
            entries.push(sum(ctx, &terms)?);
        }
    }
    Ok(entries)
}

pub(crate) fn trace_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    if let Some(v) = crate::deferred::shortcut(ctx, "trace", arguments)? {
        return Ok(Value::Expr(v));
    }

    let (dense, mut guards) = matrix_argument(ctx, "trace", arguments, 0)?;
    if !dense.is_square() {
        return Err(not_square("trace", &dense));
    }
    let diagonal: Vec<Expr> = (0..dense.rows).map(|i| dense.entry(i, i)).collect();
    let result = sum(ctx, &diagonal)?;
    super::keep_entry_domains(ctx, &dense, &[result], &mut guards)?;
    Ok(Value::Expr(with_guards(ctx, result, &guards)?))
}
