//! Reading an explicit matrix out of an expression.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, NodeView};

use super::{empty_width, matrix_function, row_entries};

/// An explicit matrix's entries, row-major.
#[derive(Clone, Debug)]
pub(crate) struct Dense {
    pub(crate) rows: usize,
    pub(crate) columns: usize,
    pub(crate) entries: Vec<Expr>,
}

impl Dense {
    pub(crate) fn entry(&self, row: usize, column: usize) -> Expr {
        self.entries[row * self.columns + column]
    }

    pub(crate) fn is_square(&self) -> bool {
        self.rows == self.columns
    }
}

/// The value under `e`'s guards, and the guards.
pub(crate) fn split_guards(ctx: &Ctx<'_>, e: Expr) -> Result<(Expr, Vec<Expr>), Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (e, Vec::new()),
    })
}

/// `value` carrying `conditions`.
pub(crate) fn with_guards(ctx: &Ctx<'_>, value: Expr, conditions: &[Expr]) -> Result<Expr, Error> {
    if conditions.is_empty() {
        return Ok(value);
    }
    ctx.guarded(value, conditions)
}

/// Borrows the explicit matrix's row tuples after forcing `e` (guards
/// already split off). Anything else raises naming `operation`.
pub(crate) fn explicit_rows<'w>(
    ctx: &Ctx<'w>,
    operation: &str,
    e: Expr,
) -> Result<(&'w [Expr], usize), Error> {
    let e = ctx.force(e)?;
    let function = matrix_function(ctx)?;
    match ctx.view(e)? {
        NodeView::Call {
            function: head,
            arguments,
        } if head == function => {
            if let Some(width) = empty_width(ctx, arguments)? {
                return Ok((&[], width));
            }
            let width = arguments
                .first()
                .map(|&row| row_entries(ctx, row))
                .transpose()?
                .flatten()
                .map_or(0, <[_]>::len);
            Ok((arguments, width))
        }
        _ => {
            let symbolic = ctx.facts(e)?.domain.shape.is_some();
            let message = if symbolic {
                format!(
                    "{operation} needs an explicit matrix; matrix symbols are not supported yet"
                )
            } else {
                format!("{operation} needs a matrix, such as Matrix([[1, 2], [3, 4]])")
            };
            Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "matrix".into(),
                },
                message,
            ))
        }
    }
}

/// The explicit matrix `e` (guards already split off), copied row-major.
pub(crate) fn read_dense(ctx: &Ctx<'_>, operation: &str, e: Expr) -> Result<Dense, Error> {
    let (rows, columns) = explicit_rows(ctx, operation, e)?;
    let mut entries = Vec::new();
    for &row in rows {
        let row = row_entries(ctx, row)?.unwrap_or(&[]);
        entries.extend_from_slice(row);
    }
    Ok(Dense {
        rows: rows.len(),
        columns,
        entries,
    })
}
