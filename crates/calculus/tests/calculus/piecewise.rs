//! Derivatives of piecewise values: branch by branch, each branch keeping
//! its own definedness; checked by `taylor_at_points` away from the
//! conditions' boundaries.

use crate::engine::*;

use crate::certificates::{check_derivative, refuted};
use crate::support::*;

#[test]
fn each_branch_is_differentiated_and_conditions_stay() {
    assert_eq!(
        derivative("Piecewise((x**2, x > 0), otherwise=x**3)", "x", 1),
        "Piecewise((2·x, x > 0), otherwise=3·x²)"
    );
    // Equal derivatives merge.
    assert_eq!(
        derivative("Piecewise((x + 1, y > 0), otherwise=x)", "x", 1),
        "1"
    );
}

#[test]
fn definedness_lost_in_a_branch_stays_on_that_branch() {
    assert_eq!(
        derivative("Piecewise((x + log(y), y > 0), otherwise=x)", "x", 1),
        "Piecewise(((1  (y ≠ 0)), y > 0), otherwise=1)"
    );
}

#[test]
fn piecewise_derivatives_are_checked_at_points() {
    with_ctx(|ctx| {
        let input = "Piecewise((x**2, y > 0), otherwise=x**3)";
        let level = check_derivative(
            ctx,
            input,
            "x",
            1,
            "Piecewise((2*x, y > 0), otherwise=3*x**2)",
        )?;
        assert_eq!(level, EvidenceLevel::NumericallyChecked);
        assert!(refuted(check_derivative(
            ctx,
            input,
            "x",
            1,
            "Piecewise((3*x**2, y > 0), otherwise=2*x)"
        )));
        Ok(())
    });
}

#[test]
#[ignore = "slow: derivatives of piecewise antiderivatives at many points"]
fn computed_piecewise_derivatives_check() {
    with_ctx(|ctx| {
        for input in [
            "Piecewise((x**(n + 1)/(n + 1), n ≠ -1), otherwise=x)",
            "Piecewise((x**2, x > 1), (x**3 + y, y ≠ 2), otherwise=x*y)",
            "Piecewise((1/x, x ≠ 0), otherwise=0) + x**2",
        ] {
            let e = parse(ctx, input);
            let result = derivative_of(ctx, e, "x", 1)?;
            let level = crate::certificates::check_derivative_expr(ctx, input, "x", 1, result)?;
            assert_eq!(level, EvidenceLevel::NumericallyChecked, "{input}");
        }
        Ok(())
    });
}
