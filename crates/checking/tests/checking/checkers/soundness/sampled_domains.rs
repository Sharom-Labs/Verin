//! Sample points take every symbol and declared function from its domain.
//! A point outside it, or a number in place of a vector, neither confirms
//! nor refutes a claim.

use verin_checking::check_claim;
use verin_kernel::*;

use super::{call, function};
use crate::checkers::is_refuted;
use crate::support::*;

/// A symbol declared in the set `domain`.
fn declared(ctx: &Ctx<'_>, name: &str, domain: Expr) -> Expr {
    let options = SymbolOptions {
        domain: Some(domain),
        ..SymbolOptions::default()
    };
    ctx.symbol(name, options).unwrap()
}

/// Checks `1 = (1 where condition)`, false at a point where the condition
/// fails.
fn holds(ctx: &Ctx<'_>, condition: Expr) -> Result<EvidenceLevel, Error> {
    let one = int(ctx, 1);
    let guarded = ctx.guarded(one, &[condition])?;
    check_claim(
        ctx,
        ctx.claim_call(BuiltinFunction::Equal, &[one, guarded])?,
    )
}

#[test]
fn numbers_do_not_stand_for_vectors() {
    with_ctx(|ctx| {
        let space = call(ctx, "EuclideanSpace", &[int(ctx, 2)]);
        let (u, v) = (declared(ctx, "u", space), declared(ctx, "v", space));
        let f = declared(ctx, "f", call(ctx, "Functions", &[space, int(ctx, 1)]));
        let t = member(ctx, "t", "Reals");
        // Every two numbers are ordered; vectors are not.
        for (a, b) in [(u, v), (ctx.apply(f, &[t])?, u)] {
            let less = ctx.claim_call(BuiltinFunction::LessOrEqual, &[a, b])?;
            let equal = ctx.claim_call(BuiltinFunction::Equal, &[a, b])?;
            for condition in [less, equal] {
                let level = holds(ctx, condition)?;
                assert_eq!(level, EvidenceLevel::Inconclusive);
            }
        }
        Ok(())
    });
}

#[test]
fn an_extended_real_is_sampled_on_the_real_line() {
    with_ctx(|ctx| {
        let t = member(ctx, "t", "ExtendedReals");
        // A square of an imaginary number would be negative.
        let square = ctx.power(t, int(ctx, 2))?;
        let condition = ctx.claim_call(BuiltinFunction::GreaterOrEqual, &[square, int(ctx, 0)])?;
        assert!(!is_refuted(holds(ctx, condition)));
        let wrong = ctx.claim_call(BuiltinFunction::GreaterOrEqual, &[t, int(ctx, 0)])?;
        assert!(is_refuted(holds(ctx, wrong)));
        Ok(())
    });
}

#[test]
fn a_function_into_an_interval_keeps_its_bounds() {
    with_ctx(|ctx| {
        let closed = ctx.construct_builtin(BuiltinFunction::False, &[])?;
        let interval = call(ctx, "Interval", &[int(ctx, 0), int(ctx, 1), closed, closed]);
        let bounded = declared(ctx, "f", call(ctx, "Functions", &[interval, int(ctx, 1)]));
        let t = member(ctx, "t", "Reals");
        let at_most_one = |head| {
            let value = ctx.apply(head, &[t])?;
            holds(
                ctx,
                ctx.claim_call(BuiltinFunction::LessOrEqual, &[value, int(ctx, 1)])?,
            )
        };
        assert!(!is_refuted(at_most_one(bounded)));
        assert!(is_refuted(at_most_one(function(ctx, "g", "Reals"))));
        Ok(())
    });
}
