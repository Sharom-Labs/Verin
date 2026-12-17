//! Rule sets: rules tried in order, the first that fires wins.

mod net;

use crate::support::*;

#[test]
fn the_first_rule_in_order_wins() {
    with_ctx(|ctx| {
        let a = placeholder(ctx, "a");
        let x = symbol(ctx, "x");
        let specific = rule(ctx, call(ctx, "f", &[x]), int(ctx, 1));
        let general = rule(ctx, call(ctx, "f", &[a]), int(ctx, 2));
        let subject = call(ctx, "f", &[x]);
        let first = rule_set(ctx, &[specific, general]);
        assert_eq!(first.rewrite(ctx, subject)?.unwrap().output, int(ctx, 1));
        let second = rule_set(ctx, &[general, specific]);
        let rewrite = second.rewrite(ctx, subject)?.unwrap();
        assert_eq!((rewrite.rule, rewrite.output), (0, int(ctx, 2)));
        Ok(())
    });
}

#[test]
fn a_rule_set_rejects_what_is_not_a_rule() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        assert!(cedar_rewriting::RuleSet::from_rules(ctx, &[x]).is_err());
        Ok(())
    });
}
