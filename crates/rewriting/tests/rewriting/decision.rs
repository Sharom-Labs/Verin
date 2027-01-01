//! `decide_condition` tells "true everywhere" from "true where defined".

use verin_kernel::BuiltinFunction as F;
use verin_rewriting::{Decision, decide_condition};

use crate::support::*;

#[test]
fn a_condition_without_a_value_somewhere_is_not_proved() {
    with_ctx(|ctx| {
        let (a, zero) = (symbol(ctx, "a"), int(ctx, 0));
        // True at every `a` where it has a value, which excludes 0.
        let inverse = power(ctx, a, int(ctx, -1));
        let partial = relation(ctx, F::Equal, inverse, inverse);
        let decision = decide_condition(ctx, partial)?;
        assert_eq!(decision, Decision::WhereDefined(true));
        assert!(!decision.proved());
        assert!(!decision.refuted());
        let open = relation(ctx, F::NotEqual, a, zero);
        assert_eq!(decide_condition(ctx, open)?, Decision::Unknown);
        let real = member(ctx, "r", "Reals");
        let square = power(ctx, real, int(ctx, 2));
        let total = relation(ctx, F::GreaterOrEqual, square, zero);
        assert!(decide_condition(ctx, total)?.proved());
        Ok(())
    });
}
