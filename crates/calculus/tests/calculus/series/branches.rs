//! Branch points and cuts: one-sided expansions split powers and
//! logarithms exactly; two-sided ones only where that holds near the point;
//! a cut met at the point raises or carries a guard.

use crate::engine::*;

use super::series;
use crate::support::{parse, text, with_ctx};

fn side_error(result: Result<Expr, Error>) -> bool {
    matches!(result, Err(Error { kind: ErrorKind::InvalidArgument { parameter }, .. }) if parameter == "side")
}

#[test]
fn logarithms_at_zero() {
    with_ctx(|ctx| {
        let s = series(ctx, "log(x + x^2)", "0", "2", SeriesExpansionSide::Right)?;
        assert_eq!(text(ctx, s), "log(x) + x - x²/2 + O(x³, x → 0⁺)");
        // log(x·(1 + x)) = log(x) + log(1 + x) also near 0 on both sides.
        let s = series(ctx, "log(x + x^2)", "0", "1", SeriesExpansionSide::Both)?;
        assert_eq!(text(ctx, s), "log(x) + x + O(x²)");
        // log(x²) is 2·log(x) only for Re x > 0.
        assert!(side_error(series(
            ctx,
            "log(x^2)",
            "0",
            "1",
            SeriesExpansionSide::Both
        )));
        let s = series(ctx, "log(x^2)", "0", "1", SeriesExpansionSide::Right)?;
        assert_eq!(text(ctx, s), "2·log(x) + O(x², x → 0⁺)");
        Ok(())
    });
}

#[test]
fn roots_at_branch_points() {
    with_ctx(|ctx| {
        // (x²)^(1/2) is |x| on the reals: it depends on the side.
        assert!(side_error(series(
            ctx,
            "sqrt(x^2 + x^3)",
            "0",
            "2",
            SeriesExpansionSide::Both
        )));
        let right = series(ctx, "sqrt(x^2 + x^3)", "0", "2", SeriesExpansionSide::Right)?;
        assert_eq!(text(ctx, right), "x + x²/2 + O(x³, x → 0⁺)");
        // On the left, in powers of t = -x > 0: √(t² - t³) = t - t²/2.
        let left = series(ctx, "sqrt(x^2 + x^3)", "0", "2", SeriesExpansionSide::Left)?;
        assert_eq!(text(ctx, left), "-x - x²/2 + O(-x³, x → 0⁻)");
        Ok(())
    });
}

#[test]
fn inverse_functions_at_branch_points() {
    with_ctx(|ctx| {
        // arccos(1 - t) = √(2t)·(1 + t/12 + ...).
        let s = series(ctx, "arccos(1 - x)", "0", "3/2", SeriesExpansionSide::Right)?;
        assert_eq!(text(ctx, s), "√2·√x + √2·x^(3/2)/12 + O(x², x → 0⁺)");
        Ok(())
    });
}

#[test]
fn cuts_away_from_branch_points() {
    with_ctx(|ctx| {
        // On the cut of log at the point: two-sided complex expansions do
        // not exist.
        assert!(side_error(series(
            ctx,
            "log(-1 + x)",
            "0",
            "1",
            SeriesExpansionSide::Both
        )));
        // Along the reals the path stays on the cut: the principal value.
        let s = series(ctx, "log(-1 + x)", "0", "1", SeriesExpansionSide::Right)?;
        assert_eq!(text(ctx, s), "π·ⅈ - x + O(x², x → 0⁺)");
        // A symbolic value at the point carries the cut guard.
        let s = series(ctx, "log(a + x)", "0", "1", SeriesExpansionSide::Both)?;
        assert_eq!(
            text(ctx, s),
            "log(a) + x/a + O(x²)  (¬(a ∈ NonpositiveReals))"
        );
        // Facts prove it away.
        let p = ctx.symbol(
            "p",
            SymbolOptions {
                domain: Some(parse(ctx, "PositiveReals")),
                ..Default::default()
            },
        )?;
        let _ = p;
        let s = series(ctx, "log(p + x)", "0", "1", SeriesExpansionSide::Both)?;
        assert_eq!(text(ctx, s), "log(p) + x/p + O(x²)");
        Ok(())
    });
}

#[test]
fn real_variables_follow_the_real_line() {
    with_ctx(|ctx| {
        let options = SymbolOptions {
            domain: Some(parse(ctx, "Reals")),
            ..Default::default()
        };
        let r = ctx.symbol("r", options)?;
        let e = parse(ctx, "log(-1 + r)");
        let up_to = parse(ctx, "1");
        let s = ctx.series_expansion(
            e,
            r,
            SeriesExpansionOptions {
                up_to: Some(up_to),
                ..Default::default()
            },
        )?;
        assert_eq!(text(ctx, s), "π·ⅈ - r + O(r²)");
        Ok(())
    });
}

/// The terms asked for are real, but the remainder leaves the real line:
/// only a one-sided expansion exists, below the cut from the right.
#[test]
fn a_truncated_argument_on_the_cut_is_followed_off_the_real_line() {
    use SeriesExpansionSide::{Both, Left, Right};
    with_ctx(|ctx| {
        let input = "log(-1 - I*x^3)";
        assert!(side_error(series(ctx, input, "0", "2", Both)));
        let below = series(ctx, input, "0", "2", Right)?;
        assert_eq!(text(ctx, below), "-π·ⅈ + O(x³, x → 0⁺)");
        let above = series(ctx, input, "0", "2", Left)?;
        assert_eq!(text(ctx, above), "π·ⅈ + O(-x³, x → 0⁻)");
        Ok(())
    });
}

/// `0·log(x - 1)` drops out on the way and leaves `x - 1 ≠ 0`. That holds
/// near 1, so the expansion doesn't state it.
#[test]
fn a_condition_that_holds_near_the_point_is_not_stated() {
    with_ctx(|ctx| {
        let s = series(
            ctx,
            "logarithmic_integral(1 + x)",
            "0",
            "1",
            SeriesExpansionSide::Right,
        )?;
        assert!(!matches!(ctx.view(s)?, NodeView::Guarded { .. }));
        Ok(())
    });
}

/// `x - i·x⁴` is real through the terms asked for, but for negative `x` it
/// lies below the cut while `x` lies on it: `log(x)` is off by `2πi` there.
#[test]
fn a_truncated_argument_at_a_branch_point_is_not_taken_for_real() {
    use SeriesExpansionSide::{Both, Right};
    with_ctx(|ctx| {
        for input in ["log(x - I*x^4)", "sqrt(x - I*x^4)"] {
            assert!(side_error(series(ctx, input, "0", "1", Both)), "{input}");
            series(ctx, input, "0", "1", Right)?;
        }
        // Real on the reals, though its expansion never ends.
        let s = series(ctx, "log(sin(x))", "0", "1", Both)?;
        assert_eq!(text(ctx, s), "log(x) + O(x²)");
        Ok(())
    });
}

/// A term dropped at the cutoff leaves its logarithm in the remainder.
#[test]
fn a_remainder_keeps_the_logarithm_of_the_first_dropped_term() {
    use SeriesExpansionSide::Right;
    with_ctx(|ctx| {
        for (input, up_to, remainder) in [
            ("log(x)", "-1", "truncated_series(x, 0, 1, 0, 0, 1)"),
            (
                "sqrt(x*log(x))",
                "0",
                "truncated_series(x, 0, 1, 1/2, 1/2, 1)",
            ),
            (
                "(x*log(x))^(3/2)",
                "1",
                "truncated_series(x, 0, 1, 3/2, 3/2, 2)",
            ),
        ] {
            let s = series(ctx, input, "0", up_to, Right)?;
            let value = match ctx.view(s)? {
                NodeView::Guarded { value, .. } => value,
                _ => s,
            };
            assert_eq!(value, parse(ctx, remainder), "{input}");
        }
        Ok(())
    });
}

/// Also where the known terms of a sum or a product meet the remainder.
#[test]
fn sums_and_products_keep_the_logarithms_they_drop() {
    use SeriesExpansionSide::Right;
    with_ctx(|ctx| {
        let logarithm = series(ctx, "log(x + x^2)", "0", "0", Right)?;
        assert_eq!(text(ctx, logarithm), "log(x) + O(x, x → 0⁺)");
        let smooth = series(ctx, "1/(1 - x)", "0", "-1", Right)?;
        let sum = ctx.series_add(logarithm, smooth, Default::default())?;
        // log(x)·log(x) meets the remainder O(x)/x.
        let pole = series(ctx, "1/x + log(x + x^2)", "0", "0", Right)?;
        let product = ctx.series_multiply(logarithm, pole, Default::default())?;
        for (value, expected) in [
            (sum, "O(log(x), x → 0⁺)"),
            (product, "log(x)/x + O(log(x)², x → 0⁺)"),
        ] {
            assert_eq!(text(ctx, value), expected);
        }
        Ok(())
    });
}
