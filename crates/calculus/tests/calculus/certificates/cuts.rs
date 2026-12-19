//! The `taylor_at_points` checker on branch cuts: a point where a
//! function's argument lies on its cut says nothing unless the path stays
//! on the real line, so cut guards check, a guard where the real path is
//! continuous is too strict, and wrong values on a real cut are refuted.

use crate::engine::*;

use super::{check_derivative_expr, refuted};
use crate::support::*;

/// `value` under the guard `¬(member ∈ set)`.
fn off(ctx: &Ctx<'_>, value: &str, member: &str, set: &str) -> Expr {
    let member = ctx
        .construct_builtin(
            BuiltinFunction::Element,
            &[parse(ctx, member), parse(ctx, set)],
        )
        .unwrap();
    let guard = ctx
        .construct_builtin(BuiltinFunction::Not, &[member])
        .unwrap();
    ctx.guarded(parse(ctx, value), &[guard]).unwrap()
}

const POWER_ACROSS_THE_CUT: &str = "exp(I*(t**2 - pi))**t";

/// Branch-cut counterexample (`Verin.MustFail.derivativePowerAcrossCut`):
/// for real `t`, `b(t) = exp(i(t² − π))` has `b(0) = −1` and `b′(0) = 0`;
/// `b(t)^t` has derivative `−iπ` at 0, but the power rule's formula gives
/// `log(−1) = +iπ`. The result's guard fails at `t = 0`, so nothing false
/// is claimed there.
#[test]
fn the_power_across_the_cut_is_not_claimed() {
    with_ctx(|ctx| {
        declare(ctx, &[("t", "Reals")]);
        let result = derivative_of(ctx, parse(ctx, POWER_ACROSS_THE_CUT), "t", 1)?;
        let NodeView::Guarded { conditions, .. } = ctx.view(result)? else {
            panic!("no guard on {}", text(ctx, result));
        };
        let [guard] = conditions else {
            panic!("guards {conditions:?}");
        };
        let zero = [(parse(ctx, "t"), parse(ctx, "0"))];
        let at_zero = ctx.substitute(*guard, &zero, SubstituteOptions::default())?;
        // −1 lies on the cut: the guard is false at t = 0.
        assert_eq!(text(ctx, at_zero), "¬(-1 ∈ NonpositiveReals)");
        Ok(())
    });
}

/// Elsewhere the result checks (the checker skips `t = 0` too).
#[test]
#[ignore = "slow: exp boxes at every point"]
fn the_power_across_the_cut_checks_elsewhere() {
    with_ctx(|ctx| {
        declare(ctx, &[("t", "Reals")]);
        let result = derivative_of(ctx, parse(ctx, POWER_ACROSS_THE_CUT), "t", 1)?;
        let level = check_derivative_expr(ctx, POWER_ACROSS_THE_CUT, "t", 1, result)?;
        assert_eq!(level, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
fn the_complex_log_cut_guard_is_proved() {
    with_ctx(|ctx| {
        let result = derivative_of(ctx, parse(ctx, "log(x)"), "x", 1)?;
        let level = check_derivative_expr(ctx, "log(x)", "x", 1, result)?;
        assert_eq!(level, EvidenceLevel::VerinProved);
        Ok(())
    });
}

#[test]
#[ignore = "slow: log and named-function boxes at most points"]
fn guarded_results_check() {
    with_ctx(|ctx| {
        for input in ["x**x", "arctan(x)", "arcsin(x)", "sqrt(x)"] {
            let result = derivative_of(ctx, parse(ctx, input), "x", 1)?;
            let level = check_derivative_expr(ctx, input, "x", 1, result)?;
            assert_eq!(level, EvidenceLevel::NumericallyChecked, "{input}");
        }
        Ok(())
    });
}

#[test]
fn nonzero_is_not_a_slit_proof_for_a_composite() {
    with_ctx(|ctx| {
        // The quotient is algebraically right. A pole test on x alone
        // cannot put x² off the cut, e.g. at x = i.
        assert_eq!(
            super::check_derivative(ctx, "log(x**2)", "x", 1, "2/x")?,
            EvidenceLevel::NumericallyChecked
        );
        Ok(())
    });
}

#[test]
fn a_guard_on_the_wrong_side_is_refuted() {
    with_ctx(|ctx| {
        // log(z) is differentiable on the positive reals.
        let strict = off(ctx, "1/z", "z", "NonnegativeReals");
        assert!(refuted(check_derivative_expr(
            ctx, "log(z)", "z", 1, strict
        )));
        Ok(())
    });
}

#[test]
fn a_cut_guard_on_a_real_path_is_too_strict() {
    with_ctx(|ctx| {
        // Along the reals, log(x) has derivative 1/x for x < 0 too.
        declare(ctx, &[("x", "Reals")]);
        let strict = off(ctx, "1/x", "x", "NonpositiveReals");
        assert!(refuted(check_derivative_expr(
            ctx, "log(x)", "x", 1, strict
        )));
        Ok(())
    });
}

#[test]
fn a_wrong_value_on_a_real_cut_is_refuted() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        // Right for x > 0 only.
        let wrong = parse(ctx, "sign(x)/x");
        assert!(refuted(check_derivative_expr(ctx, "log(x)", "x", 1, wrong)));
        Ok(())
    });
}
