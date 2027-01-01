//! `replace_matching`: passes, order, fixed points, step bounds, recording.

use std::sync::Arc;

use verin_kernel::*;
use verin_rewriting::{Order, ReplaceOptions, operation_count, replace_matching};

use crate::support::*;

fn f_to_g(ctx: &Ctx<'_>) -> Expr {
    let a = placeholder(ctx, "a");
    rule(ctx, call(ctx, "f", &[a]), call(ctx, "g", &[a]))
}

#[test]
fn one_outermost_pass_does_not_enter_what_it_rewrote() {
    with_ctx(|ctx| {
        let rules = rule_set(ctx, &[f_to_g(ctx)]);
        let x = symbol(ctx, "x");
        let nested = call(ctx, "f", &[call(ctx, "f", &[x])]);
        let once = replace_matching(ctx, nested, &rules, ReplaceOptions::default())?;
        assert_eq!(once, call(ctx, "g", &[call(ctx, "f", &[x])]));
        let innermost = ReplaceOptions {
            order: Order::Innermost,
            ..ReplaceOptions::default()
        };
        let both = replace_matching(ctx, nested, &rules, innermost)?;
        assert_eq!(both, call(ctx, "g", &[call(ctx, "g", &[x])]));
        Ok(())
    });
}

#[test]
fn repeating_reaches_a_fixed_point() {
    with_ctx(|ctx| {
        let rules = rule_set(ctx, &[f_to_g(ctx)]);
        let x = symbol(ctx, "x");
        let nested = call(ctx, "f", &[call(ctx, "f", &[x])]);
        let repeat = ReplaceOptions {
            repeat: true,
            ..ReplaceOptions::default()
        };
        let result = replace_matching(ctx, nested, &rules, repeat)?;
        assert_eq!(result, call(ctx, "g", &[call(ctx, "g", &[x])]));
        Ok(())
    });
}

#[test]
fn a_rule_that_never_finishes_hits_the_step_bound() {
    with_ctx(|ctx| {
        let a = placeholder(ctx, "a");
        let growing = rule(
            ctx,
            call(ctx, "f", &[a]),
            call(ctx, "f", &[call(ctx, "f", &[a])]),
        );
        let rules = rule_set(ctx, &[growing]);
        let options = ReplaceOptions {
            repeat: true,
            maximum_steps: 20,
            ..ReplaceOptions::default()
        };
        let error = replace_matching(ctx, call(ctx, "f", &[symbol(ctx, "x")]), &rules, options)
            .unwrap_err();
        assert!(error.message.contains("20 steps"), "{}", error.message);
        Ok(())
    });
}

#[test]
fn rules_apply_inside_sums_and_rebuild_through_construction() {
    with_ctx(|ctx| {
        let rules = rule_set(ctx, &[f_to_g(ctx)]);
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let sum = add(ctx, &[call(ctx, "f", &[x]), call(ctx, "g", &[x]), y]);
        let result = replace_matching(ctx, sum, &rules, ReplaceOptions::default())?;
        let gx = call(ctx, "g", &[x]);
        assert_eq!(result, add(ctx, &[multiply(ctx, &[int(ctx, 2), gx]), y]));
        Ok(())
    });
}

#[test]
fn guards_are_kept() {
    with_ctx(|ctx| {
        let rules = rule_set(ctx, &[f_to_g(ctx)]);
        let x = symbol(ctx, "x");
        let condition = relation(ctx, BuiltinFunction::NotEqual, x, int(ctx, 0));
        let guarded = ctx.guarded(call(ctx, "f", &[x]), &[condition])?;
        let result = replace_matching(ctx, guarded, &rules, ReplaceOptions::default())?;
        assert_eq!(result, ctx.guarded(call(ctx, "g", &[x]), &[condition])?);
        Ok(())
    });
}

#[test]
fn each_rewrite_is_recorded_citing_library_theorems() {
    let settings = Settings {
        recording: true,
        ..Settings::default()
    };
    let steps = Arc::new(Steps::default());
    let recorder = steps.clone();
    with_settings(settings, move |ctx| {
        ctx.with_recorder(recorder, |ctx| {
            let x = symbol(ctx, "x");
            let library = library(ctx, f_to_g(ctx), "Verin.Rules.example");
            let nested = call(
                ctx,
                "h",
                &[call(ctx, "f", &[x]), call(ctx, "f", &[int(ctx, 1)])],
            );
            replace_matching(ctx, nested, &library, ReplaceOptions::default())
        })?;
        Ok(())
    });
    let steps = steps.0.lock().unwrap();
    let rewrites: Vec<&Step> = steps.iter().filter(|step| step.rule.is_some()).collect();
    assert_eq!(rewrites.len(), 2);
    assert_eq!(rewrites[0].rule.as_ref().unwrap().0, "Verin.Rules.example");
}

#[test]
fn a_sequence_placeholder_is_not_entered() {
    with_ctx(|ctx| {
        // Its `minimum` is no argument of the expression, and it counts as
        // no operation.
        let tail = call(
            ctx,
            "sequence_pattern_variable",
            &[int(ctx, 77), int(ctx, 0)],
        );
        let subject = call(ctx, "f", &[int(ctx, 0), tail]);
        let rules = rule_set(ctx, &[rule(ctx, int(ctx, 0), int(ctx, 1))]);
        let result = replace_matching(ctx, subject, &rules, ReplaceOptions::default())?;
        assert_eq!(result, call(ctx, "f", &[int(ctx, 1), tail]));
        assert_eq!(operation_count(ctx, tail, false)?.to_i64(), Some(0));
        Ok(())
    });
}

#[test]
fn bound_symbols_of_different_domains_are_set_aside_one_after_another() {
    with_ctx(|ctx| {
        for (name, domain) in [("x", "Reals"), ("n", "Integers"), ("y", "Reals")] {
            let bound = member(ctx, name, domain);
            let rules = rule_set(ctx, &[rule(ctx, bound, int(ctx, 3))]);
            let limit = |e| call(ctx, "limit", &[call(ctx, "f", &[bound]), bound, e]);
            let result = replace_matching(ctx, limit(bound), &rules, ReplaceOptions::default())?;
            assert_eq!(result, limit(int(ctx, 3)));
        }
        Ok(())
    });
}

#[test]
fn the_whole_is_tried_after_a_part_brings_a_condition() {
    with_ctx(|ctx| {
        let (a, x) = (placeholder(ctx, "a"), symbol(ctx, "x"));
        let zero = int(ctx, 0);
        let on = |e| relation(ctx, BuiltinFunction::NotEqual, e, zero);
        let reduce = rule(ctx, call(ctx, "h", &[a]), ctx.guarded(a, &[on(a)])?);
        let rules = rule_set(ctx, &[reduce, f_to_g(ctx)]);
        let e = call(ctx, "f", &[call(ctx, "h", &[x])]);
        let expected = ctx.guarded(call(ctx, "g", &[x]), &[on(x)])?;
        let innermost = ReplaceOptions {
            order: Order::Innermost,
            ..ReplaceOptions::default()
        };
        assert_eq!(replace_matching(ctx, e, &rules, innermost)?, expected);
        let repeat = ReplaceOptions {
            repeat: true,
            ..ReplaceOptions::default()
        };
        assert_eq!(replace_matching(ctx, e, &rules, repeat)?, expected);
        Ok(())
    });
}
