//! What the rebuild enters and what it leaves alone.

use verin_kernel::*;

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

#[test]
fn a_new_guard_reaches_the_accumulator_without_leaking_outside_the_sum() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let rx = root_of_square(ctx, x)?;
        let ry = root_of_square(ctx, y)?;
        let gx = relation(ctx, BuiltinFunction::GreaterOrEqual, x, int(ctx, 0));
        let gy = relation(ctx, BuiltinFunction::GreaterOrEqual, y, int(ctx, 0));
        let unguarded = ctx.add(rx, ry)?;
        let partial = ctx.add(assume(ctx, rx, gx)?, ry)?;
        assert_eq!(parts(ctx, partial).0, ctx.add(x, ry)?);
        let result = ctx.add(partial, assume(ctx, ry, gy)?)?;
        let expected = ctx.add(x, ctx.multiply(int(ctx, 2), y)?)?;
        assert_eq!(result, ctx.guarded(expected, &[gx, gy])?);
        assert_eq!(ctx.add(rx, ry)?, unguarded);
        Ok(())
    });
}

#[test]
fn a_lifted_guard_reaches_an_argument_of_a_symbolic_call() {
    with_ctx(|ctx| {
        let t = symbol(ctx, "t");
        let f = symbol(ctx, "f");
        let root = root_of_square(ctx, t)?;
        let guard = relation(ctx, BuiltinFunction::GreaterOrEqual, t, int(ctx, 0));
        let actual = ctx.apply(f, &[assume(ctx, root, guard)?, root])?;
        assert_eq!(actual, ctx.guarded(ctx.apply(f, &[t, t])?, &[guard])?);
        Ok(())
    });
}
