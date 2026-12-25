//! The symbols an expression depends on.

use verin_kernel::{Ctx, Error, Expr, IdSet};

/// The symbols occurring free in `e`, in canonical order: every symbol
/// reachable from it (heads of applications such as `f` in `f(t)`, guard
/// conditions, lambda bodies, and rule patterns included), except those a
/// `for_all` or `exists` binds inside its body. Pending values are forced.
/// Each distinct node is visited once.
pub fn free_symbols(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    let mut found = IdSet::default();
    ctx.collect_free_symbols(e, &mut found)?;
    let mut symbols: Vec<Expr> = found.into_iter().collect();
    symbols.sort_by(|&a, &b| ctx.compare(a, b));
    Ok(symbols)
}
