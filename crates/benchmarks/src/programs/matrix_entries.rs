//! SymPy's benchmark suite, `benchmarks/matrices.py`: `TimeMatrixGetItem`
//! reads every entry of a `5 × 5` zero matrix, `m[i, j]` row by row. Its
//! four classes (mutable and immutable, dense and sparse) are one Cedar
//! matrix. The matrix is built in setup, as the original's `setup` builds
//! it.

use cedar::*;

use super::integer;
use crate::session::{Program, Session};

fn entries(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let zero = integer(ctx, 0)?;
    let rows = vec![vec![zero; 5]; 5];
    let m = ctx.matrix(&rows, MatrixOptions::default())?;
    let read = session.measure(|| -> Result<Vec<Expr>, Error> {
        let mut read = Vec::with_capacity(25);
        for i in 0..5 {
            for j in 0..5 {
                read.push(ctx.entry(
                    m,
                    &Integer::from_i64(i),
                    &Integer::from_i64(j),
                    EntryOptions::default(),
                )?);
            }
        }
        Ok(read)
    })?;
    let zeros = read.iter().filter(|&&entry| entry == zero).count();
    Ok(format!("{} entries, {zeros} zero", read.len()))
}

pub(crate) fn programs() -> Vec<(String, Program)> {
    const CLASS: &str = "sympy-bench:benchmarks.matrices:TimeMatrixGetItem.";
    [
        "MutableDenseMatrix",
        "ImmutableDenseMatrix",
        "MutableSparseMatrix",
        "ImmutableSparseMatrix",
    ]
    .iter()
    .map(|kind| (format!("{CLASS}time_{kind}_getitem[0]"), entries as Program))
    .collect()
}
