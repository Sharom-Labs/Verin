//! Ring identities hold for commuting finite numbers. Parts that may be
//! infinite, or that do not commute, must not stand for such numbers.

use verin_kernel::*;

use super::{add, call, certificate, not_proved, power, times, tuple};
use crate::support::*;

fn expansion(ctx: &Ctx<'_>, input: Expr, result: Expr) -> Result<EvidenceLevel, Error> {
    assert_ne!(input, result, "the two sides must be different expressions");
    let payload = vec![input, result];
    certificate(ctx, "expansion", tuple(ctx, &payload), payload)
}

#[test]
fn an_infinity_does_not_distribute() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        for infinity in [BuiltinFunction::Infinity, BuiltinFunction::NegativeInfinity] {
            let infinity = ctx.construct_builtin(infinity, &[])?;
            // At x = -1/2 the left side is infinite, and the right side is
            // a difference of infinities.
            let left = times(ctx, add(ctx, &[x, int(ctx, 1)]), infinity);
            let right = add(ctx, &[times(ctx, x, infinity), infinity]);
            assert!(not_proved(expansion(ctx, left, right)));
        }
        Ok(())
    });
}

#[test]
fn matrices_do_not_commute() {
    with_ctx(|ctx| {
        let (zero, one) = (int(ctx, 0), int(ctx, 1));
        let matrix = |rows: [[Expr; 2]; 2]| {
            let rows = rows.map(|row| tuple(ctx, &row));
            call(ctx, "matrix", &rows)
        };
        let a = matrix([[zero, one], [zero, zero]]);
        let b = matrix([[zero, zero], [one, zero]]);
        // The products are diag(1, 0) and diag(0, 1).
        let (left, right) = (times(ctx, a, b), times(ctx, b, a));
        assert!(not_proved(expansion(ctx, left, right)));
        Ok(())
    });
}

#[test]
fn a_resultant_needs_finite_coefficients() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let t = member(ctx, "t", "ExtendedReals");
        // t*(t + 1) - t^2 is t for finite t, and undefined at infinity.
        let hidden = add(
            ctx,
            &[
                times(ctx, t, add(ctx, &[t, int(ctx, 1)])),
                times(ctx, int(ctx, -1), power(ctx, t, 2)),
            ],
        );
        let first = add(ctx, &[x, hidden]);
        let payload = vec![first, x, x, times(ctx, int(ctx, -1), t)];
        assert!(not_proved(certificate(
            ctx,
            "resultant",
            tuple(ctx, &payload),
            payload
        )));
        Ok(())
    });
}

#[test]
fn a_finite_function_value_still_distributes() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let sine = call(ctx, "sin", &[y]);
        let left = times(ctx, x, add(ctx, &[sine, int(ctx, 1)]));
        let right = add(ctx, &[times(ctx, x, sine), x]);
        assert_eq!(expansion(ctx, left, right)?, EvidenceLevel::VerinProved);
        Ok(())
    });
}
