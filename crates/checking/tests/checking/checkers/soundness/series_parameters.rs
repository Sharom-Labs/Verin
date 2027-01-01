//! A parameter of a series expansion must be a finite number: the proof
//! cancels its multiples.

use verin_kernel::*;

use super::{add, call, checked, not_proved, times};
use crate::support::*;

/// The expansion of `(x + 1)*c - c` at zero answered by `c*x`.
fn with_parameter(ctx: &Ctx<'_>, c: Expr) -> Result<EvidenceLevel, Error> {
    let x = symbol(ctx, "x");
    let (zero, one, two) = (int(ctx, 0), int(ctx, 1), int(ctx, 2));
    let expression = add(
        ctx,
        &[
            times(ctx, add(ctx, &[x, one]), c),
            times(ctx, int(ctx, -1), c),
        ],
    );
    // Powers from 1 to 2, without logarithms.
    let series = call(ctx, "truncated_series", &[x, zero, zero, one, two, zero, c]);
    checked(
        ctx,
        "series_expansion",
        &[
            Value::Expr(expression),
            Value::Expr(x),
            Value::Expr(zero),
            Value::Expr(one),
            Value::Text("both".into()),
        ],
        Value::Expr(series),
    )
}

#[test]
fn a_series_parameter_is_a_finite_number() {
    with_ctx(|ctx| {
        // At c = oo the input is a difference of infinities.
        for (name, domain) in [("r", "ExtendedReals"), ("z", "ExtendedComplexes")] {
            let level = with_parameter(ctx, member(ctx, name, domain));
            assert!(not_proved(level));
        }
        assert_eq!(
            with_parameter(ctx, symbol(ctx, "c"))?,
            EvidenceLevel::VerinProved
        );
        Ok(())
    });
}
