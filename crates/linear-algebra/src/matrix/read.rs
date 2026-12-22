//! Reading an explicit matrix out of an expression.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, NodeView};

use super::{SYMMETRIC_MATRIX, empty_width, matrix_function, row_entries};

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

/// Borrowed row storage with the logical width, without expanding packed rows.
pub(crate) struct Rows<'w> {
    rows: &'w [Expr],
    pub(crate) columns: usize,
    packed: bool,
}

impl<'w> Rows<'w> {
    pub(crate) fn len(&self) -> usize {
        self.rows.len()
    }

    pub(crate) fn row(
        &self,
        ctx: &Ctx<'w>,
        i: usize,
    ) -> Result<std::borrow::Cow<'w, [Expr]>, Error> {
        if self.packed {
            (0..self.columns)
                .map(|j| self.entry(ctx, i, j))
                .collect::<Result<Vec<_>, _>>()
                .map(std::borrow::Cow::Owned)
        } else {
            Ok(std::borrow::Cow::Borrowed(
                row_entries(ctx, self.rows[i])?.unwrap_or(&[]),
            ))
        }
    }

    pub(crate) fn entry(&self, ctx: &Ctx<'w>, i: usize, j: usize) -> Result<Expr, Error> {
        let (i, j) = if self.packed && i < j { (j, i) } else { (i, j) };
        Ok(row_entries(ctx, self.rows[i])?.unwrap_or(&[])[j])
    }
}

/// Borrows the explicit matrix's rows after forcing `e` (guards already
/// split off). Anything else raises naming `operation`.
pub(crate) fn explicit_rows<'w>(
    ctx: &Ctx<'w>,
    operation: &str,
    e: Expr,
) -> Result<Rows<'w>, Error> {
    let e = ctx.force(e)?;
    let function = matrix_function(ctx)?;
    match ctx.view(e)? {
        NodeView::Call {
            function: head,
            arguments,
        } if head == function => {
            if let Some(width) = empty_width(ctx, arguments)? {
                return Ok(Rows {
                    rows: &[],
                    columns: width,
                    packed: false,
                });
            }
            let width = arguments
                .first()
                .map(|&row| row_entries(ctx, row))
                .transpose()?
                .flatten()
                .map_or(0, <[_]>::len);
            Ok(Rows {
                rows: arguments,
                columns: width,
                packed: false,
            })
        }
        NodeView::Call {
            function: head,
            arguments,
        } if Some(head) == ctx.registry().function(SYMMETRIC_MATRIX) => Ok(Rows {
            rows: arguments,
            columns: arguments.len(),
            packed: true,
        }),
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
    let rows = explicit_rows(ctx, operation, e)?;
    let columns = rows.columns;
    let mut entries = Vec::new();
    if rows.packed {
        let lower = rows
            .rows
            .iter()
            .map(|&row| Ok(row_entries(ctx, row)?.unwrap_or(&[])))
            .collect::<Result<Vec<_>, Error>>()?;
        for i in 0..rows.len() {
            ctx.check()?;
            entries.extend((0..columns).map(|j| lower[i.max(j)][i.min(j)]));
        }
    } else {
        for &row in rows.rows {
            let row = row_entries(ctx, row)?.unwrap_or(&[]);
            entries.extend_from_slice(row);
        }
    }
    Ok(Dense {
        rows: rows.len(),
        columns,
        entries,
    })
}
