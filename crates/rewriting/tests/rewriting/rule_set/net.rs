//! The decision tree finds the same first rule as trying every rule.

use verin_kernel::*;

use crate::support::*;

/// Rules of several shapes: by head, by literal, by placeholder, by
/// commutative structure, with defaults.
fn varied_rules(ctx: &Ctx<'_>) -> Vec<Expr> {
    let (a, b) = (placeholder(ctx, "a"), placeholder(ctx, "b"));
    let n = optional(ctx, "n", 1);
    let c = optional(ctx, "c", 0);
    let x = symbol(ctx, "x");
    let one = int(ctx, 1);
    vec![
        rule(ctx, call(ctx, "f", &[x]), one),
        rule(ctx, call(ctx, "f", &[call(ctx, "g", &[a])]), a),
        rule(ctx, call(ctx, "f", &[a, a]), a),
        rule(
            ctx,
            call(ctx, "h", &[add(ctx, &[a, call(ctx, "g", &[b])])]),
            b,
        ),
        rule(ctx, call(ctx, "h", &[power(ctx, a, n)]), n),
        rule(
            ctx,
            call(ctx, "k", &[add(ctx, &[c, call(ctx, "g", &[b])])]),
            c,
        ),
        rule(ctx, call(ctx, "f", &[a]), a),
        rule(
            ctx,
            multiply(ctx, &[call(ctx, "g", &[a]), call(ctx, "h", &[b])]),
            b,
        ),
        rule(ctx, a, one),
    ]
}

#[test]
fn tree_and_linear_trial_agree_on_varied_subjects() {
    with_ctx(|ctx| {
        let rules = rule_set(ctx, &varied_rules(ctx));
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let gx = call(ctx, "g", &[x]);
        let subjects = [
            call(ctx, "f", &[x]),
            call(ctx, "f", &[y]),
            call(ctx, "f", &[gx]),
            call(ctx, "f", &[y, y]),
            call(ctx, "h", &[add(ctx, &[y, gx])]),
            call(ctx, "h", &[power(ctx, y, int(ctx, 3))]),
            call(ctx, "h", &[y]),
            call(ctx, "k", &[gx]),
            multiply(ctx, &[gx, call(ctx, "h", &[y])]),
            x,
        ];
        for subject in subjects {
            assert_eq!(
                rules.rewrite(ctx, subject)?,
                rules.rewrite_linear(ctx, subject)?
            );
        }
        Ok(())
    });
}

#[test]
fn the_tree_skips_rules_whose_heads_are_absent() {
    with_ctx(|ctx| {
        let a = placeholder(ctx, "a");
        let rules: Vec<Expr> = ["f", "g", "h"]
            .iter()
            .map(|name| rule(ctx, call(ctx, name, &[a]), call(ctx, "k", &[a])))
            .collect();
        let rules = rule_set(ctx, &rules);
        let x = symbol(ctx, "x");
        let rewrite = rules.rewrite(ctx, call(ctx, "h", &[x]))?.unwrap();
        assert_eq!(rewrite.rule, 2);
        assert_eq!(rules.rewrite(ctx, call(ctx, "k", &[x]))?, None);
        Ok(())
    });
}
