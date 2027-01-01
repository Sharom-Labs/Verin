//! A claim about a symbol declared in an interval is made for the members
//! of that interval only: a point outside it refutes nothing.

use verin_checking::check_claim;
use verin_kernel::*;

use super::call;
use crate::checkers::is_refuted;
use crate::support::*;

fn between(ctx: &Ctx<'_>, name: &str, lower: Expr, upper: Expr) -> Expr {
    let closed = ctx.construct_builtin(BuiltinFunction::False, &[]).unwrap();
    let options = SymbolOptions {
        domain: Some(call(ctx, "Interval", &[lower, upper, closed, closed])),
        ..SymbolOptions::default()
    };
    ctx.symbol(name, options).unwrap()
}

/// Checks `1 = (1 where left <= right)`, false at a point where the
/// condition fails.
fn at_most(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<EvidenceLevel, Error> {
    let one = int(ctx, 1);
    let condition = ctx.claim_call(BuiltinFunction::LessOrEqual, &[left, right])?;
    let guarded = ctx.guarded(one, &[condition])?;
    let claim = ctx.claim_call(BuiltinFunction::Equal, &[one, guarded])?;
    check_claim(ctx, claim)
}

#[test]
fn a_bound_of_the_interval_is_not_refuted() {
    with_ctx(|ctx| {
        for (name, lower, upper) in [("x", 0, 1), ("y", 100, 200)] {
            let x = between(ctx, name, int(ctx, lower), int(ctx, upper));
            assert_eq!(
                at_most(ctx, x, int(ctx, upper))?,
                EvidenceLevel::NumericallyChecked
            );
            // Some members lie above the lower end.
            assert!(is_refuted(at_most(ctx, x, int(ctx, lower))));
        }
        Ok(())
    });
}

#[test]
fn a_symbolic_end_is_respected() {
    with_ctx(|ctx| {
        let a = member(ctx, "a", "Reals");
        let x = between(ctx, "x", int(ctx, 0), a);
        assert!(!is_refuted(at_most(ctx, x, a)));
        assert!(!is_refuted(at_most(ctx, int(ctx, 0), x)));
        Ok(())
    });
}

#[test]
fn an_infinite_end_excludes_no_number() {
    with_ctx(|ctx| {
        let infinity = ctx.construct_builtin(BuiltinFunction::Infinity, &[])?;
        let x = between(ctx, "x", int(ctx, 3), infinity);
        assert_eq!(
            at_most(ctx, int(ctx, 3), x)?,
            EvidenceLevel::NumericallyChecked
        );
        assert!(is_refuted(at_most(ctx, x, int(ctx, 3))));
        Ok(())
    });
}
