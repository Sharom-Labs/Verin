//! `matrix`, `identity_matrix`, `zero_matrix`, `shape`, `entry`, `transpose`.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, Integer, NodeView, Value};

use verin_kernel::{StaticNotation as N, StaticNotations};

use super::{expression, invalid, matrix_argument, size};
use crate::matrix::{build, explicit_rows, row_entries, split_guards, with_guards};
use crate::symbolic::integer;

pub(crate) fn matrix_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (input, domain) = match arguments {
        [input] | [input, Value::Nothing] => (input, None),
        [input, Value::Expr(domain)] => (input, Some(*domain)),
        _ => {
            return Err(invalid(
                "entry_domain",
                "give a matrix entry ring or omit entry_domain",
            ));
        }
    };
    if let Value::Expr(matrix) = input {
        let forced = ctx.force(*matrix)?;
        let (value, guards) = crate::matrix::split_guards(ctx, forced)?;
        let (old, body) = crate::matrix::strict::explicit(ctx, value)?;
        let dense = crate::matrix::read_dense(ctx, "Matrix", body)?;
        return match domain {
            Some(domain) if Some(domain) != old => {
                crate::matrix::strict::matrix(ctx, dense, domain, &guards)
            }
            _ => Ok(Value::Expr(forced)),
        };
    }
    let Value::List(rows) = input else {
        return Err(invalid("rows", "give an existing matrix or a list of rows"));
    };
    let mut entries = Vec::new();
    let mut columns = None;
    for row in rows {
        let Value::List(row) = row else {
            return Err(invalid(
                "rows",
                "each row of a matrix must be a list of entries",
            ));
        };
        if columns.is_some_and(|columns| columns != row.len()) {
            return Err(Error::new(
                ErrorKind::ShapeMismatch,
                "the rows of a matrix must all have the same length",
            ));
        }
        columns = Some(row.len());
        for entry in row {
            let Value::Expr(entry) = entry else {
                return Err(invalid("rows", "matrix entries must be expressions"));
            };
            entries.push(*entry);
        }
    }
    let columns = columns.unwrap_or(0);
    if let Some(domain) = domain {
        return crate::matrix::strict::matrix(
            ctx,
            crate::matrix::Dense {
                rows: rows.len(),
                columns,
                entries,
            },
            domain,
            &[],
        );
    }
    Ok(Value::Expr(build(ctx, rows.len(), columns, &entries)?))
}

pub(crate) fn identity_matrix_operation(
    ctx: &Ctx<'_>,
    arguments: &[Value],
) -> Result<Value, Error> {
    let n = size(arguments, 0, "size")?;
    let (zero, one) = (integer(ctx, 0)?, integer(ctx, 1)?);
    let mut entries = vec![zero; n * n];
    for index in 0..n {
        entries[index * n + index] = one;
    }
    Ok(Value::Expr(build(ctx, n, n, &entries)?))
}

pub(crate) fn zero_matrix_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let rows = size(arguments, 0, "rows")?;
    let columns = size(arguments, 1, "columns")?;
    let entries = vec![integer(ctx, 0)?; rows * columns];
    Ok(Value::Expr(build(ctx, rows, columns, &entries)?))
}

/// Read from the build-time facts, so matrix symbols and pending values
/// answer without computing.
pub(crate) fn shape_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let e = expression("shape", arguments, 0)?;
    let facts = ctx.facts(e)?;
    let Some(shape) = &facts.domain.shape else {
        return Err(invalid("matrix", "shape needs a matrix-valued expression"));
    };
    Ok(Value::List(
        shape
            .0
            .iter()
            .map(|&dimension| Value::Expr(dimension))
            .collect(),
    ))
}

pub(crate) fn entry_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    if let Some(v) = crate::deferred::shortcut(ctx, "entry", arguments)? {
        return Ok(Value::Expr(v));
    }

    let matrix = expression("entry", arguments, 0)?;
    let (value, guards) = split_guards(ctx, ctx.force(matrix)?)?;
    let (rows, columns) = explicit_rows(ctx, "entry", value)?;
    let row = size(arguments, 1, "row")?;
    let column = size(arguments, 2, "column")?;
    if row >= rows.len() || column >= columns {
        return Err(invalid(
            if row >= rows.len() { "row" } else { "column" },
            format!(
                "entry ({row}, {column}) is outside this {} × {} matrix; rows and columns count from 0",
                rows.len(),
                columns
            ),
        ));
    }
    let entries = row_entries(ctx, rows[row])?.unwrap_or(&[]);
    Ok(Value::Expr(with_guards(ctx, entries[column], &guards)?))
}

static VECTOR_PROJECTIONS: [N; 2] = [
    N::operation("column", |ctx, args| axis_vector(ctx, args, false), 0),
    N::operation("row", |ctx, args| axis_vector(ctx, args, true), 0),
];
pub(crate) const NOTATIONS: StaticNotations = StaticNotations::new(&VECTOR_PROJECTIONS);

fn axis_vector(ctx: &Ctx<'_>, args: &[Value], row: bool) -> Result<Value, Error> {
    let axis = if row { "row" } else { "column" };
    let index = size(args, 1, "index")?;
    let matrix = expression(axis, args, 0)?;
    let (value, guards) = split_guards(ctx, ctx.force(matrix)?)?;
    let (_, value) = crate::matrix::strict::explicit(ctx, value)?;
    if !crate::deferred::explicit(ctx, value)?
        && let Some(shape) = &ctx.facts(value)?.domain.shape
        && let [rows, columns] = shape.0.as_slice()
    {
        let extent = |dim| match ctx.view(dim)? {
            NodeView::Integer(n) => Ok(n.to_i64().and_then(|n| u32::try_from(n).ok())),
            _ => Ok::<_, Error>(None),
        };
        let (len, width) = if row {
            (*rows, *columns)
        } else {
            (*columns, *rows)
        };
        let len = extent(len)?
            .ok_or_else(|| invalid("matrix", "the indexed matrix axis needs a known length"))?;
        check_index(axis, index, len as usize)?;
        let width = extent(width)?
            .ok_or_else(|| invalid("matrix", "the projected vector needs a known length"))?;
        let index = ctx.integer(Integer::from_u64(index as u64))?;
        let entries = (0..width)
            .map(|i| {
                ctx.check()?;
                let i = ctx.integer(Integer::from_u64(u64::from(i)))?;
                let (r, c) = if row { (index, i) } else { (i, index) };
                crate::deferred::raw(ctx, "entry", &[value, r, c])
            })
            .collect::<Result<Vec<_>, _>>()?;
        let vector = crate::geometry::vector(ctx, &entries)?;
        return Ok(Value::Expr(with_guards(ctx, vector, &guards)?));
    }
    let (rows, columns) = explicit_rows(ctx, axis, value)?;
    let length = if row { rows.len() } else { columns };
    check_index(axis, index, length)?;
    let vector = if row {
        crate::geometry::vector(ctx, row_entries(ctx, rows[index])?.unwrap_or(&[]))?
    } else {
        let entries = rows
            .iter()
            .map(|&row| {
                ctx.check()?;
                Ok(row_entries(ctx, row)?.unwrap_or(&[])[index])
            })
            .collect::<Result<Vec<_>, Error>>()?;
        crate::geometry::vector(ctx, &entries)?
    };
    Ok(Value::Expr(with_guards(ctx, vector, &guards)?))
}

fn check_index(axis: &str, index: usize, length: usize) -> Result<(), Error> {
    if index >= length {
        return Err(invalid(
            "index",
            format!(
                "{axis} index {index} is outside this axis of length {length}; indices count from 0"
            ),
        ));
    }
    Ok(())
}

pub(crate) fn transpose_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    if let Some(v) = crate::deferred::shortcut(ctx, "transpose", arguments)? {
        return Ok(Value::Expr(v));
    }

    let (dense, guards) = matrix_argument(ctx, "transpose", arguments, 0)?;
    let mut entries: Vec<Expr> = Vec::with_capacity(dense.entries.len());
    for column in 0..dense.columns {
        for row in 0..dense.rows {
            entries.push(dense.entry(row, column));
        }
    }
    let result = build(ctx, dense.columns, dense.rows, &entries)?;
    Ok(Value::Expr(with_guards(ctx, result, &guards)?))
}
