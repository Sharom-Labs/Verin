use cedar_kernel::*;
use cedar_rewriting::free_symbols;

use super::{applied, tuple};
use crate::support::*;

#[test]
fn symbols_come_once_in_canonical_order() {
    with_ctx(|ctx| {
        let (x, y, z) = (symbol(ctx, "x"), symbol(ctx, "y"), symbol(ctx, "z"));
        let e = add(ctx, &[call(ctx, "f", &[z, y]), multiply(ctx, &[x, z])]);
        assert_eq!(free_symbols(ctx, e)?, vec![x, y, z]);
        assert_eq!(free_symbols(ctx, int(ctx, 3))?, vec![]);
        Ok(())
    });
}

#[test]
fn the_head_of_an_application_and_guard_conditions_count() {
    with_ctx(|ctx| {
        let (t, x, q) = (symbol(ctx, "t"), symbol(ctx, "x"), symbol(ctx, "q"));
        let e = tuple(ctx, &[applied(ctx, "q", t)]);
        assert_eq!(free_symbols(ctx, e)?, vec![q, t]);
        let condition = relation(ctx, BuiltinFunction::NotEqual, t, int(ctx, 0));
        let guarded = ctx.guarded(x, &[condition])?;
        assert_eq!(free_symbols(ctx, guarded)?, vec![t, x]);
        Ok(())
    });
}

#[test]
fn for_all_and_exists_bind_their_symbols() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let body = relation(ctx, BuiltinFunction::Equal, add(ctx, &[x, y]), int(ctx, 0));
        let bound = ctx.construct_builtin(BuiltinFunction::ForAll, &[x, body])?;
        assert_eq!(free_symbols(ctx, bound)?, vec![y]);
        // Free outside the binder, bound inside it.
        let both = tuple(ctx, &[bound, x]);
        assert_eq!(free_symbols(ctx, both)?, vec![x, y]);
        Ok(())
    });
}
