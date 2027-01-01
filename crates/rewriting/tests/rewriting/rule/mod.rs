//! Rules as pure expressions, equal up to renaming their placeholders.

mod equation;

use verin_kernel::*;
use verin_rewriting::is_rule;

use crate::support::*;

#[test]
fn rules_are_equal_up_to_renaming() {
    with_ctx(|ctx| {
        let (a, b) = (placeholder(ctx, "a"), placeholder(ctx, "b"));
        let (y, z) = (placeholder(ctx, "y"), placeholder(ctx, "z"));
        let first = rule(ctx, call(ctx, "f", &[a, b]), call(ctx, "g", &[b, a]));
        let second = rule(ctx, call(ctx, "f", &[z, y]), call(ctx, "g", &[y, z]));
        assert_eq!(first, second);
        assert!(is_rule(ctx, first)?);
        Ok(())
    });
}

#[test]
fn renaming_inside_commutative_calls_gives_the_same_rule() {
    with_ctx(|ctx| {
        let (a, b) = (placeholder(ctx, "a"), placeholder(ctx, "b"));
        let (c, z) = (placeholder(ctx, "c"), placeholder(ctx, "z"));
        let fa = call(ctx, "f", &[a]);
        let first = rule(ctx, multiply(ctx, &[a, b]), fa);
        // `z` sorts after `c`, unlike `a` before `b`: the numbering must not care.
        let second = rule(ctx, multiply(ctx, &[z, c]), call(ctx, "f", &[z]));
        let third = rule(ctx, multiply(ctx, &[z, c]), call(ctx, "f", &[c]));
        assert_eq!(first, second);
        assert_eq!(first, third);
        // Placeholders that are not interchangeable stay apart.
        let gb = call(ctx, "g", &[b]);
        let fourth = rule(ctx, add(ctx, &[fa, gb]), a);
        let fifth = rule(ctx, add(ctx, &[fa, gb]), b);
        assert_ne!(fourth, fifth);
        Ok(())
    });
}

#[test]
fn different_rules_differ() {
    with_ctx(|ctx| {
        let (a, b) = (placeholder(ctx, "a"), placeholder(ctx, "b"));
        let pattern = call(ctx, "f", &[a, b]);
        assert_ne!(rule(ctx, pattern, a), rule(ctx, pattern, b));
        let positive = placeholder_in(ctx, "a", "PositiveReals");
        assert_ne!(
            rule(ctx, call(ctx, "f", &[a]), a),
            rule(ctx, call(ctx, "f", &[positive]), positive)
        );
        Ok(())
    });
}

#[test]
fn two_placeholders_with_one_name_raise() {
    with_ctx(|ctx| {
        let a = placeholder(ctx, "a");
        let real_a = placeholder_in(ctx, "a", "Reals");
        let pattern = call(ctx, "f", &[a, real_a]);
        assert!(verin_rewriting::rule(ctx, pattern, a, None).is_err());
        Ok(())
    });
}

#[test]
fn a_placeholder_the_pattern_does_not_bind_raises() {
    with_ctx(|ctx| {
        let (a, b) = (placeholder(ctx, "a"), placeholder(ctx, "b"));
        let pattern = call(ctx, "f", &[a]);
        let error = verin_rewriting::rule(ctx, pattern, b, None).unwrap_err();
        assert!(error.message.contains("'b'"), "{}", error.message);
        let condition = relation(ctx, BuiltinFunction::Greater, b, int(ctx, 0));
        assert!(verin_rewriting::rule(ctx, pattern, a, Some(condition)).is_err());
        Ok(())
    });
}

#[test]
fn a_bound_rule_part_cannot_be_reused_as_a_pattern() {
    with_ctx(|ctx| {
        let a = placeholder(ctx, "a");
        let first = rule(ctx, call(ctx, "f", &[a]), a);
        // The rule's own pattern holds bound placeholders.
        let NodeView::Call {
            arguments: &[lambda],
            ..
        } = ctx.view(first)?
        else {
            panic!("a rule is a call of one lambda");
        };
        let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
            panic!("a rule holds a lambda");
        };
        assert!(verin_rewriting::rule(ctx, body, body, None).is_err());
        Ok(())
    });
}

#[test]
fn a_rule_keeps_the_conditions_of_its_sides() {
    with_ctx(|ctx| {
        let (a, x) = (placeholder(ctx, "a"), symbol(ctx, "x"));
        let (f, g) = (|e| call(ctx, "f", &[e]), |e| call(ctx, "g", &[e]));
        // `e·a/a`, which is `e` where a ≠ 0.
        let inverse = power(ctx, a, int(ctx, -1));
        let over = |e| multiply(ctx, &[e, a, inverse]);
        let truth = relation(
            ctx,
            BuiltinFunction::Greater,
            over(int(ctx, 2)),
            int(ctx, 1),
        );
        let on_x = relation(ctx, BuiltinFunction::NotEqual, x, int(ctx, 0));
        let expected = ctx.guarded(g(x), &[on_x])?;
        for rule in [
            rule(ctx, f(a), over(g(a))),
            rule(ctx, over(f(a)), g(a)),
            rule_where(ctx, f(a), g(a), truth),
        ] {
            let fired = rule_set(ctx, &[rule]).rewrite(ctx, f(x))?.unwrap();
            assert_eq!(fired.output, expected);
        }
        Ok(())
    });
}
