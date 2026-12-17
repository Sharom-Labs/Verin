//! A condition contradicting what the value carries raises.

use cedar_kernel::*;

use crate::support::*;

#[test]
fn contradicting_a_declared_domain_raises() {
    with_ctx(|ctx| {
        let t = member(ctx, "t", "PositiveReals");
        let n = member(ctx, "n", "Naturals");
        let zero = int(ctx, 0);
        for (e, condition) in [
            (t, relation(ctx, BuiltinFunction::Less, t, zero)),
            (t, relation(ctx, BuiltinFunction::Equal, t, zero)),
            (n, relation(ctx, BuiltinFunction::Less, n, zero)),
            (
                t,
                relation(ctx, BuiltinFunction::Element, t, set(ctx, "NegativeReals")),
            ),
        ] {
            assert!(is_undefined(assume(ctx, e, condition)));
        }
        Ok(())
    });
}

#[test]
fn contradicting_a_guard_raises() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let zero = int(ctx, 0);
        // x/x carries x != 0.
        let one = quotient(ctx, x)?;
        assert!(is_undefined(assume(
            ctx,
            one,
            relation(ctx, BuiltinFunction::Equal, x, zero)
        )));
        let positive = assume(ctx, x, relation(ctx, BuiltinFunction::Greater, x, zero))?;
        let negative = relation(ctx, BuiltinFunction::LessOrEqual, x, zero);
        assert!(is_undefined(assume(ctx, positive, negative)));
        Ok(())
    });
}

#[test]
fn contradictions_within_one_condition_raise() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let zero = int(ctx, 0);
        let both = ctx.construct_builtin(
            BuiltinFunction::And,
            &[
                relation(ctx, BuiltinFunction::Greater, x, zero),
                relation(ctx, BuiltinFunction::Less, x, zero),
            ],
        )?;
        assert!(is_undefined(assume(ctx, x, both)));
        let never = ctx.construct_builtin(BuiltinFunction::False, &[])?;
        assert!(is_undefined(assume(ctx, x, never)));
        // A false comparison of numbers.
        let false_order = relation(ctx, BuiltinFunction::Less, int(ctx, 1), zero);
        assert!(is_undefined(assume(ctx, x, false_order)));
        Ok(())
    });
}

#[test]
fn a_value_undefined_under_the_condition_raises() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let reciprocal = ctx.power(x, int(ctx, -1))?;
        let zero = relation(ctx, BuiltinFunction::Equal, x, int(ctx, 0));
        assert!(is_undefined(assume(ctx, reciprocal, zero)));
        Ok(())
    });
}
