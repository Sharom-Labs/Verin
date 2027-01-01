//! `where=`: a rule fires only when its condition is proved.

use verin_kernel::*;

use crate::support::*;

fn split_log(ctx: &Ctx<'_>) -> Expr {
    let (a, b) = (placeholder(ctx, "a"), placeholder(ctx, "b"));
    let log = |e: Expr| ctx.construct_builtin(BuiltinFunction::Log, &[e]).unwrap();
    let condition = ctx
        .construct_builtin(
            BuiltinFunction::And,
            &[
                relation(ctx, BuiltinFunction::Greater, a, int(ctx, 0)),
                relation(ctx, BuiltinFunction::Greater, b, int(ctx, 0)),
            ],
        )
        .unwrap();
    rule_where(
        ctx,
        log(multiply(ctx, &[a, b])),
        add(ctx, &[log(a), log(b)]),
        condition,
    )
}

#[test]
fn a_proved_condition_fires() {
    with_ctx(|ctx| {
        let rules = rule_set(ctx, &[split_log(ctx)]);
        let (x, y) = (
            member(ctx, "x", "PositiveReals"),
            member(ctx, "y", "PositiveReals"),
        );
        let log = |e: Expr| ctx.construct_builtin(BuiltinFunction::Log, &[e]).unwrap();
        let rewrite = rules.rewrite(ctx, log(multiply(ctx, &[x, y])))?.unwrap();
        assert_eq!(rewrite.output, add(ctx, &[log(x), log(y)]));
        Ok(())
    });
}

#[test]
fn an_unknown_condition_never_fires() {
    with_ctx(|ctx| {
        let rules = rule_set(ctx, &[split_log(ctx)]);
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let log = |e: Expr| ctx.construct_builtin(BuiltinFunction::Log, &[e]).unwrap();
        assert_eq!(rules.rewrite(ctx, log(multiply(ctx, &[x, y])))?, None);
        Ok(())
    });
}

#[test]
fn another_split_can_satisfy_the_condition() {
    with_ctx(|ctx| {
        let rules = rule_set(ctx, &[split_log(ctx)]);
        // Some split of `2 p q` has both parts positive; every split of
        // `-2 p q` has a negative part.
        let p = member(ctx, "p", "PositiveReals");
        let q = member(ctx, "q", "PositiveReals");
        let log = |e: Expr| ctx.construct_builtin(BuiltinFunction::Log, &[e]).unwrap();
        let product = multiply(ctx, &[int(ctx, 2), p, q]);
        let output = rules.rewrite(ctx, log(product))?.unwrap().output;
        let negative = multiply(ctx, &[int(ctx, -2), p, q]);
        assert_ne!(output, log(product));
        assert_eq!(rules.rewrite(ctx, log(negative))?, None);
        Ok(())
    });
}

#[test]
fn equality_and_membership_are_decided_from_facts() {
    with_ctx(|ctx| {
        let (a, b) = (placeholder(ctx, "a"), placeholder(ctx, "b"));
        let pattern = call(ctx, "f", &[a, b]);
        let equal = ctx.construct_builtin(BuiltinFunction::Equal, &[a, b])?;
        let element =
            ctx.construct_builtin(BuiltinFunction::Element, &[a, set(ctx, "Integers")])?;
        let same = rule_set(ctx, &[rule_where(ctx, pattern, a, equal)]);
        let integral = rule_set(ctx, &[rule_where(ctx, pattern, b, element)]);
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        assert!(same.rewrite(ctx, call(ctx, "f", &[x, x]))?.is_some());
        assert!(same.rewrite(ctx, call(ctx, "f", &[x, y]))?.is_none());
        assert!(
            same.rewrite(ctx, call(ctx, "f", &[int(ctx, 1), int(ctx, 2)]))?
                .is_none()
        );
        assert!(
            integral
                .rewrite(ctx, call(ctx, "f", &[int(ctx, 3), x]))?
                .is_some()
        );
        assert!(integral.rewrite(ctx, call(ctx, "f", &[x, x]))?.is_none());
        Ok(())
    });
}

#[test]
fn an_undefined_condition_never_fires() {
    with_ctx(|ctx| {
        let a = placeholder_in(ctx, "a", "Reals");
        let reciprocal = power(ctx, add(ctx, &[a, int(ctx, -1)]), int(ctx, -1));
        let condition = relation(ctx, BuiltinFunction::Greater, reciprocal, int(ctx, 0));
        let rules = rule_set(
            ctx,
            &[rule_where(
                ctx,
                call(ctx, "f", &[a]),
                call(ctx, "g", &[a]),
                condition,
            )],
        );
        // `1/(a - 1) > 0` at 1, then at 3.
        assert_eq!(rules.rewrite(ctx, call(ctx, "f", &[int(ctx, 1)]))?, None);
        let fired = rules.rewrite(ctx, call(ctx, "f", &[int(ctx, 3)]))?.unwrap();
        assert_eq!(fired.output, call(ctx, "g", &[int(ctx, 3)]));
        Ok(())
    });
}

#[test]
fn a_condition_says_nothing_where_it_is_undefined() {
    with_ctx(|ctx| {
        let (a, b, x) = (
            placeholder(ctx, "a"),
            placeholder(ctx, "b"),
            symbol(ctx, "x"),
        );
        let inverse = |e| power(ctx, e, int(ctx, -1));
        // `1/a = 1/a` is true except at 0, where it is undefined.
        let condition = relation(ctx, BuiltinFunction::Equal, inverse(a), inverse(a));
        let f = |e: &[Expr]| call(ctx, "f", e);
        let g = |e| call(ctx, "g", &[e]);
        let plain = rule_set(ctx, &[rule_where(ctx, f(&[a, b]), g(a), condition)]);
        assert_eq!(plain.rewrite(ctx, f(&[x, x]))?, None);
        assert_eq!(plain.rewrite_linear(ctx, f(&[x, x]))?, None);
        // The subject is undefined at 0, in each of these ways.
        let cube = power(ctx, x, int(ctx, -3));
        for other in [inverse(x), cube, add(ctx, &[int(ctx, 1), inverse(x)])] {
            let fired = plain.rewrite(ctx, f(&[x, other]))?.unwrap();
            assert_eq!(fired.output, g(x));
        }
        // A limit at 0 may exist where its expression is undefined.
        let limit = call(ctx, "limit", &[inverse(x), x, int(ctx, 0)]);
        assert_eq!(plain.rewrite(ctx, f(&[x, limit]))?, None);
        // The output is undefined at 0.
        let kept = rule_set(ctx, &[rule_where(ctx, f(&[a]), g(inverse(a)), condition)]);
        let fired = kept.rewrite(ctx, f(&[x]))?.unwrap();
        assert_eq!(fired.output, g(inverse(x)));
        // No 0 among the values.
        let p = member(ctx, "p", "PositiveReals");
        assert!(plain.rewrite(ctx, f(&[p, p]))?.is_some());
        Ok(())
    });
}

#[test]
fn an_operand_of_the_output_that_is_not_read_excludes_no_point() {
    with_ctx(|ctx| {
        let (a, x) = (placeholder(ctx, "a"), symbol(ctx, "x"));
        let inverse = power(ctx, a, int(ctx, -1));
        let equal = |left, right| relation(ctx, BuiltinFunction::Equal, left, right);
        let (vanishes, partial) = (equal(a, int(ctx, 0)), equal(inverse, int(ctx, 2)));
        // `a = 0 ∨ 1/a = 2` is true at 0, where the condition is undefined.
        for (parts, fires) in [([partial, vanishes], true), ([vanishes, partial], false)] {
            let output = call(
                ctx,
                "g",
                &[ctx.construct_builtin(BuiltinFunction::Or, &parts)?],
            );
            let pattern = call(ctx, "f", &[a]);
            let rule = rule_where(ctx, pattern, output, equal(inverse, inverse));
            let fired = rule_set(ctx, &[rule]).rewrite(ctx, call(ctx, "f", &[x]))?;
            assert_eq!(fired.is_some(), fires);
        }
        Ok(())
    });
}
