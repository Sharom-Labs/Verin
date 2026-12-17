//! What the rebuild enters and what it leaves alone.

use cedar_kernel::*;

use crate::support::*;

#[test]
fn held_parts_and_binders_are_left_as_written() {
    with_ctx(|ctx| {
        let t = symbol(ctx, "t");
        let root = root_of_square(ctx, t)?;
        let condition = relation(ctx, BuiltinFunction::GreaterOrEqual, t, int(ctx, 0));
        let held = ctx.construct_builtin(BuiltinFunction::Hold, &[root])?;
        assert_eq!(parts(ctx, assume(ctx, held, condition)?).0, held);
        // In "for all t", t is bound: not the t the condition is about.
        let body = relation(ctx, BuiltinFunction::Equal, root, t);
        let for_all = ctx.construct_builtin(BuiltinFunction::ForAll, &[t, body])?;
        assert_eq!(parts(ctx, assume(ctx, for_all, condition)?).0, for_all);
        Ok(())
    });
}

#[test]
fn lambda_bodies_are_rebuilt_for_their_free_symbols() {
    with_ctx(|ctx| {
        let t = symbol(ctx, "t");
        let body = ctx.add(root_of_square(ctx, t)?, ctx.slot(0)?)?;
        let lambda = ctx.lambda(1, body)?;
        let condition = relation(ctx, BuiltinFunction::GreaterOrEqual, t, int(ctx, 0));
        let expected = ctx.lambda(1, ctx.add(t, ctx.slot(0)?)?)?;
        assert_eq!(parts(ctx, assume(ctx, lambda, condition)?).0, expected);
        Ok(())
    });
}

#[test]
fn assuming_leaves_stored_facts_unchanged() {
    with_ctx(|ctx| {
        let t = symbol(ctx, "t");
        let root = root_of_square(ctx, t)?;
        let condition = relation(ctx, BuiltinFunction::GreaterOrEqual, t, int(ctx, 0));
        assume(ctx, root, condition)?;
        // Outside the assumption, t is still an arbitrary complex number.
        assert!(!ctx.facts(t)?.bits.contains(FactBits::NONNEGATIVE));
        assert_ne!(root_of_square(ctx, t)?, t);
        Ok(())
    });
}
