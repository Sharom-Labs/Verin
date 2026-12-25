//! The symbols an expression depends on.

use verin_kernel::{Ctx, Error, Expr, IdSet};

/// The symbols occurring free in `e`, in canonical order: every symbol
/// reachable from it (heads of applications such as `f` in `f(t)`, guard
/// conditions, lambda bodies, and rule patterns included), except those a
/// call binds in its arguments, as `for_all(x, …)`, `limit(e, x, to)`, and
/// `solve(equations, (x,))` do with `x`. An unevaluated `integral(f, x)`
/// is a function of `x`, so there `x` is free. Pending values are forced.
/// The cost is linear in the number of distinct nodes for each distinct
/// bound symbol.
pub fn free_symbols(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    let mut found = IdSet::default();
    ctx.collect_free_symbols(e, &mut found)?;
    let mut symbols: Vec<Expr> = found.into_iter().collect();
    symbols.sort_by(|&a, &b| ctx.compare(a, b));
    Ok(symbols)
}
