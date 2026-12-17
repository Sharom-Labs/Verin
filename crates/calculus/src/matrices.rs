//! Explicit matrices, read and built through the registry's `matrix`
//! function (owned by `cedar-linear-algebra`; areas never compile against
//! each other): `matrix(tuple(row...), ...)`.

use cedar_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, FunctionId, NodeView};

/// The registered `matrix` function's exact name.
const MATRIX: &str = "matrix";

/// An explicit matrix's entries, row-major.
pub(crate) struct Dense {
    pub(crate) rows: usize,
    pub(crate) columns: usize,
    pub(crate) entries: Vec<Expr>,
}

fn matrix_function(ctx: &Ctx<'_>) -> Option<FunctionId> {
    ctx.registry().function(MATRIX)
}

/// The entries of `e` if it is an explicit matrix.
pub(crate) fn read(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Dense>, Error> {
    let Some(function) = matrix_function(ctx) else {
        return Ok(None);
    };
    let NodeView::Call {
        function: head,
        arguments: rows,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if head != function {
        return Ok(None);
    }
    let mut entries = Vec::new();
    let mut columns = 0;
    for &row in rows {
        if let NodeView::Call { arguments, .. } = ctx.view(row)? {
            columns = arguments.len();
            entries.extend_from_slice(arguments);
        }
    }
    Ok(Some(Dense {
        rows: rows.len(),
        columns,
        entries,
    }))
}

/// The explicit matrix with these entries, row-major.
pub(crate) fn build(ctx: &Ctx<'_>, dense: &Dense) -> Result<Expr, Error> {
    let function = matrix_function(ctx)
        .ok_or_else(|| Error::new(ErrorKind::Internal, "the matrix function is not registered"))?;
    let mut rows = Vec::with_capacity(dense.rows);
    for row in dense.entries.chunks(dense.columns.max(1)).take(dense.rows) {
        rows.push(ctx.construct_builtin(BuiltinFunction::Tuple, row)?);
    }
    ctx.construct(function, &rows)
}
