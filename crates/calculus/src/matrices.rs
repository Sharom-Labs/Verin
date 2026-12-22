//! Explicit matrices, read and built through the registry's `matrix`
//! function (owned by `verin-linear-algebra`; areas never compile against
//! each other): `matrix(tuple(row...), ...)`.

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, FunctionId, Integer, NodeView};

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
        if Some(head) != ctx.registry().function("symmetric_matrix") {
            return Ok(None);
        }
        let lower = rows
            .iter()
            .map(|&row| match ctx.view(row)? {
                NodeView::Call { arguments, .. } => Ok(arguments),
                _ => Err(Error::new(ErrorKind::Internal, "invalid packed matrix row")),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let n = lower.len();
        let mut entries = Vec::new();
        for i in 0..n {
            ctx.check()?;
            for j in 0..n {
                entries.push(lower[i.max(j)][i.min(j)]);
            }
        }
        return Ok(Some(Dense {
            rows: n,
            columns: n,
            entries,
        }));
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
    if dense.rows == 0 && dense.columns > 0 {
        let width = ctx.integer(Integer::from_u64(dense.columns as u64))?;
        return ctx.construct(function, &[width]);
    }
    let mut rows = Vec::with_capacity(dense.rows);
    for i in 0..dense.rows {
        let row = &dense.entries[i * dense.columns..(i + 1) * dense.columns];
        rows.push(ctx.construct_builtin(BuiltinFunction::Tuple, row)?);
    }
    ctx.construct(function, &rows)
}

/// Builds a square matrix from just the entries on and below its diagonal.
pub(crate) fn build_symmetric(ctx: &Ctx<'_>, n: usize, lower: &[Expr]) -> Result<Expr, Error> {
    let function = ctx.registry().function("symmetric_matrix").ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            "the symmetric matrix function is not registered",
        )
    })?;
    let mut rows = Vec::with_capacity(n);
    let mut first = 0;
    for width in 1..=n {
        let end = first + width;
        rows.push(ctx.construct_builtin(BuiltinFunction::Tuple, &lower[first..end])?);
        first = end;
    }
    ctx.construct(function, &rows)
}
