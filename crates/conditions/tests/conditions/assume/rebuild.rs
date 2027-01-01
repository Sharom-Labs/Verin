//! What the rebuild enters and what it leaves alone.

use verin_api::{AssumeOptions, ConditionsOperations};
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

/// `e` under `condition`, without the condition.
fn under(ctx: &Ctx<'_>, e: Expr, condition: Expr) -> Result<Expr, Error> {
    Ok(parts(ctx, assume(ctx, e, condition)?).0)
}

#[test]
fn a_fact_stays_outside_the_calls_that_bind_its_symbol() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let (rx, ry) = (root_of_square(ctx, x)?, root_of_square(ctx, y)?);
        let unknowns = |e| ctx.construct_builtin(BuiltinFunction::Tuple, &[e]);
        let both = |a, b| ctx.multiply(a, ctx.add(b, int(ctx, 1))?);
        let positive = relation(ctx, BuiltinFunction::Greater, x, int(ctx, 0));
        // The bound one approaches 0 from below, runs over an interval
        // below 0, or is any number. A factor in y is rebuilt with x.
        type Binder = fn(&Ctx<'_>, Expr, Expr, Expr) -> Result<Expr, Error>;
        let binders: [Binder; 4] = [
            |ctx, e, v, _| call(ctx, "limit", &[e, v, int(ctx, 0), int(ctx, -1)]),
            |ctx, e, v, _| call(ctx, "integral", &[e, v]),
            |ctx, e, v, _| call(ctx, "ImageSet", &[e, v]),
            |ctx, e, _, names| call(ctx, "solve", &[e, names]),
        ];
        for binder in binders {
            let e = binder(ctx, rx, x, unknowns(x)?)?;
            assert_eq!(under(ctx, e, positive)?, e);
            // About the other symbol, it holds inside.
            let e = binder(ctx, both(rx, ry)?, y, unknowns(y)?)?;
            let expected = binder(ctx, both(x, ry)?, y, unknowns(y)?)?;
            assert_eq!(under(ctx, e, positive)?, expected);
            // Inside two binders of x, and beside them.
            let inner = binder(ctx, rx, x, unknowns(x)?)?;
            let outer = binder(ctx, inner, y, unknowns(y)?)?;
            let f = symbol(ctx, "f");
            let e = ctx.apply(f, &[rx, outer, inner, rx])?;
            let expected = ctx.apply(f, &[x, outer, inner, x])?;
            assert_eq!(under(ctx, e, positive)?, expected);
        }
        Ok(())
    });
}

#[test]
fn a_fact_holds_at_the_point_of_a_limit() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let root = root_of_square(ctx, x)?;
        let positive = relation(ctx, BuiltinFunction::Greater, x, int(ctx, 0));
        let e = call(ctx, "limit", &[root, x, root])?;
        let expected = call(ctx, "limit", &[root, x, x])?;
        assert_eq!(under(ctx, e, positive)?, expected);
        // The point's own limit binds x again.
        let e = call(ctx, "limit", &[e, x, root])?;
        let expected = call(ctx, "limit", &[call(ctx, "limit", &[root, x, root])?, x, x])?;
        assert_eq!(under(ctx, e, positive)?, expected);
        Ok(())
    });
}

#[test]
fn a_known_value_is_not_put_in_for_a_bound_symbol() {
    with_ctx(|ctx| {
        let (x, one) = (member(ctx, "x", "Reals"), int(ctx, 1));
        let options = AssumeOptions {
            refine: true,
            ..AssumeOptions::default()
        };
        let condition = relation(ctx, BuiltinFunction::Equal, x, one);
        let square = ctx.power(x, int(ctx, 2))?;
        let e = call(ctx, "limit", &[square, x, x])?;
        let result = parts(ctx, ctx.assume(e, condition, options)?).0;
        assert_eq!(result, call(ctx, "limit", &[square, x, one])?);
        Ok(())
    });
}

#[test]
fn a_fact_about_a_slot_does_not_enter_a_lambda() {
    with_ctx(|ctx| {
        let (slot, f) = (ctx.slot(0)?, symbol(ctx, "f"));
        let lambda = ctx.lambda(1, root_of_square(ctx, slot)?)?;
        let condition = relation(ctx, BuiltinFunction::GreaterOrEqual, slot, int(ctx, 0));
        let e = ctx.apply(f, &[slot, lambda])?;
        assert_eq!(under(ctx, e, condition)?, e);
        Ok(())
    });
}

#[test]
fn a_later_operand_may_be_undefined_under_the_condition_of_the_first() {
    use BuiltinFunction as F;
    with_ctx(|ctx| {
        let (x, y) = (member(ctx, "x", "Reals"), member(ctx, "y", "Reals"));
        let zero = int(ctx, 0);
        let vanishes = relation(ctx, F::Equal, x, zero);
        let first = ctx.guarded(relation(ctx, F::Greater, y, zero), &[vanishes])?;
        let reciprocal = ctx.power(x, int(ctx, -1))?;
        let second = relation(ctx, F::Greater, reciprocal, zero);
        // At `x = 0` and `y = -1` the conjunction is false.
        let both = ctx.construct_builtin(F::And, &[first, second]);
        assert!(both.is_ok(), "{both:?}");
        Ok(())
    });
}

#[test]
fn a_test_that_is_false_only_where_defined_keeps_its_branch() {
    use BuiltinFunction as F;
    with_ctx(|ctx| {
        let x = member(ctx, "x", "Reals");
        let (zero, one, two) = (int(ctx, 0), int(ctx, 1), int(ctx, 2));
        let truth = ctx.construct_builtin(F::True, &[])?;
        let condition = relation(ctx, F::GreaterOrEqual, x, zero);
        let assumed = |test| {
            let value = ctx.construct_builtin(F::Piecewise, &[one, test, two, truth])?;
            assume(ctx, value, condition)
        };
        let plain = ctx.guarded(two, &[condition])?;
        // `x < 0` has a value everywhere, so its branch goes. `x**-2 < 0`
        // has none at `x = 0`, where the piecewise value is undefined.
        assert_eq!(assumed(relation(ctx, F::Less, x, zero))?, plain);
        let reciprocal = ctx.power(x, int(ctx, -2))?;
        assert_ne!(assumed(relation(ctx, F::Less, reciprocal, zero))?, plain);
        Ok(())
    });
}

#[test]
fn a_branch_goes_where_its_test_fails_before_an_undefined_operand() {
    use BuiltinFunction as F;
    with_ctx(|ctx| {
        let (p, zero, one) = (member(ctx, "p", "Reals"), int(ctx, 0), int(ctx, 1));
        let reciprocal = ctx.power(p, int(ctx, -1))?;
        let vanishes = relation(ctx, F::Equal, p, zero);
        // 1/p where p ≠ 0 and 1/p > 1, and 1 where p = 0.
        let test = ctx.construct_builtin(
            F::And,
            &[
                relation(ctx, F::NotEqual, p, zero),
                relation(ctx, F::Greater, reciprocal, one),
            ],
        )?;
        let value = ctx.construct_builtin(F::Piecewise, &[reciprocal, test, one, vanishes])?;
        let options = AssumeOptions {
            refine: true,
            ..Default::default()
        };
        assert_eq!(
            ctx.assume(value, vanishes, options)?,
            ctx.guarded(one, &[vanishes])?
        );
        Ok(())
    });
}
