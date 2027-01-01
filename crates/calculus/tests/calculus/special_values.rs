//! A derivative rule needs the analytic domain of a special function; a
//! term that the derivative drops needs only its value.

use crate::engine::*;

use crate::support::*;

fn call(ctx: &Ctx<'_>, name: &str, arguments: &[&str]) -> Expr {
    let arguments: Vec<Expr> = arguments.iter().map(|a| parse(ctx, a)).collect();
    let function = ctx.registry().function(name).unwrap();
    ctx.construct(function, &arguments).unwrap()
}

fn series(ctx: &Ctx<'_>, z: &str, upper: &[&str], lower: &[&str]) -> Expr {
    let tuple = |parts: &[&str]| {
        let parts: Vec<Expr> = parts.iter().map(|p| parse(ctx, p)).collect();
        ctx.construct_builtin(BuiltinFunction::Tuple, &parts)
            .unwrap()
    };
    let function = ctx.registry().function("hypergeometric").unwrap();
    ctx.construct(function, &[parse(ctx, z), tuple(upper), tuple(lower)])
        .unwrap()
}

/// The derivative of `x + term` with respect to `x`.
fn beside_x(ctx: &Ctx<'_>, term: Expr) -> Result<Expr, Error> {
    derivative_of(ctx, ctx.add(parse(ctx, "x"), term)?, "x", 1)
}

#[test]
fn a_dropped_value_outside_the_analytic_domain_is_still_defined() {
    with_ctx(|ctx| {
        for term in [
            // log(4)/3, by the continuation off [1, ∞).
            series(ctx, "-3", &["1", "1"], &["2"]),
            // 1 + 1/2: the series ends before its zero denominator.
            series(ctx, "1/2", &["-1"], &["-1"]),
            // 1/(2 - 1), the endpoint of the cut.
            call(ctx, "generalized_exponential_integral", &["0", "2"]),
            // 0, at the branch point of x^(1/3).
            call(ctx, "modified_bessel_first_kind", &["0", "1/3"]),
            // A real amplitude past π/2.
            call(ctx, "elliptic_integral_first_kind", &["3", "1/2"]),
        ] {
            let result = beside_x(ctx, term)?;
            assert_eq!(text(ctx, result), "1", "{}", text(ctx, term));
        }
        Ok(())
    });
}

#[test]
fn a_dropped_value_at_the_branch_point_needs_its_convergent_order() {
    with_ctx(|ctx| {
        let result = beside_x(ctx, call(ctx, "polylog", &["1", "s"]))?;
        assert_eq!(text(ctx, result), "1  (real_part(s) > 1)");
        Ok(())
    });
}

#[test]
fn a_dropped_jacobi_value_may_have_a_nonreal_argument() {
    with_ctx(|ctx| {
        let result = beside_x(ctx, call(ctx, "jacobi_sn", &["I", "1/2"]))?;
        let NodeView::Guarded { conditions, .. } = ctx.view(result)? else {
            panic!("the poles are not excluded: {}", text(ctx, result));
        };
        let &[condition] = conditions else {
            panic!("more than one condition: {}", text(ctx, result));
        };
        assert!(
            matches!(ctx.view(condition)?, NodeView::Call { function, .. } if function == BuiltinFunction::Or.id())
        );
        Ok(())
    });
}

/// At the end of the cut the value exists and the derivative does not, so a
/// result with such values must still exclude the cut.
#[test]
fn a_value_at_the_branch_point_does_not_state_the_cut_guard() {
    with_ctx(|ctx| {
        declare(ctx, &[("z", "PositiveReals"), ("w", "NonnegativeReals")]);
        for (e, variable) in [
            (call(ctx, "polylog", &["z", "3"]), "z"),
            (call(ctx, "lerch_transcendent", &["z", "3", "1"]), "z"),
            (
                call(ctx, "generalized_exponential_integral", &["w", "3"]),
                "w",
            ),
        ] {
            let result = derivative_of(ctx, e, variable, 1)?;
            assert!(
                matches!(ctx.view(result)?, NodeView::Guarded { .. }),
                "{}",
                text(ctx, result)
            );
        }
        Ok(())
    });
}

#[test]
fn a_polynomial_with_a_nonpositive_lower_parameter_has_a_derivative() {
    with_ctx(|ctx| {
        // 1 + z.
        let e = series(ctx, "z", &["-1"], &["-1"]);
        let result = derivative_of(ctx, e, "z", 1)?;
        assert!(!matches!(ctx.view(result)?, NodeView::Guarded { .. }));
        Ok(())
    });
}
