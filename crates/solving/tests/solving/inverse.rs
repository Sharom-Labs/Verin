//! One function of the unknown, inverted with every branch.
use crate::support::*;
use verin_api::SolvingOperations;

#[test]
fn sine_zero_is_a_family_over_the_integers() {
    assert_eq!(solved("sin(x)", "x"), "ImageSet(_0·π, _0)");
}

#[test]
fn a_complex_exponential_has_every_logarithm() {
    assert_eq!(
        solved("exp(x) - a", "x"),
        "Piecewise((ImageSet(2·_0·π·ⅈ + log(a), _0), a ≠ 0), (FiniteSet(), a = 0))"
    );
}

#[test]
fn a_real_exponential_needs_a_positive_value() {
    assert_eq!(
        solved_declared(&[("x", "Reals")], "exp(x) - a", "x"),
        "Piecewise((FiniteSet(log(a)), a > 0), (FiniteSet(), ¬(a > 0)))"
    );
}

#[test]
fn a_polynomial_in_the_function_is_solved_first() {
    assert_eq!(
        solved_declared(&[("x", "Reals")], "exp(2*x) - 3*exp(x) + 2", "x"),
        "FiniteSet(0, log(2))"
    );
}

#[test]
fn the_argument_is_solved_after_inverting() {
    assert_eq!(
        solved_declared(&[("x", "Reals")], "log(2*x + 1) - 3", "x"),
        "FiniteSet((exp(3) - 1)/2)"
    );
}

#[test]
fn cosine_of_a_general_value_has_two_families() {
    assert_eq!(
        solved("cos(x) - a", "x"),
        "union(ImageSet(2·_0·π + arccos(a), _0), ImageSet(2·_0·π - arccos(a), _0))"
    );
}

#[test]
fn lambert_w_has_two_real_branches_between_its_minimum_and_zero() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for (input, expected) in [
            ("x*exp(x) + 1", "FiniteSet()"),
            ("x*exp(x) + 1/E", "FiniteSet(-1)"),
            (
                "2*x*exp(x) + 1/2",
                "FiniteSet(lambert_w(-1/4,0),lambert_w(-1/4,-1))",
            ),
            ("x*exp(x)", "FiniteSet(0)"),
            ("x*exp(x) - E", "FiniteSet(1)"),
        ] {
            let sol = solve_with(ctx, input, "x", "inverse")?;
            let set = ctx.solution_set(sol, Default::default())?;
            assert_eq!(set, parse(ctx, expected), "{input}: {}", text(ctx, set));
        }
        Ok(())
    });
}

#[test]
fn a_real_lambert_target_is_pulled_back_through_a_quadratic() {
    use verin_api::RewritingOperations;

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for (residual, branch, probes) in [
            ("(x^2+x)*exp(x^2+x) = 1", "lambert_w(1)", ["2", "6"]),
            ("(x^2+x)*exp(2*(x^2+x)) = 1", "lambert_w(2)", ["4", "12"]),
        ] {
            let answer = solve_with(ctx, residual, "x", "auto")?;
            assert!(
                ctx.is_complete(answer, Default::default())?,
                "{residual}: {}",
                cases_text(ctx, answer)
            );
            let roots = ctx.solution_values(answer, Default::default())?;
            assert_eq!(roots.len(), 2, "{residual}");
            // Probe the exact dependence on W with values for which the
            // inner quadratic has independently known integer roots.
            for (probe, expected) in probes.into_iter().zip([["-2", "1"], ["-3", "2"]]) {
                let replacement = [(parse(ctx, branch), parse(ctx, probe))];
                let actual = roots
                    .iter()
                    .map(|root| {
                        ctx.force(ctx.substitute(root[0], &replacement, Default::default())?)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                for value in expected {
                    assert!(
                        actual.contains(&parse(ctx, value)),
                        "{residual} at {branch} = {probe}: {actual:?}"
                    );
                }
            }
        }
        Ok(())
    });
}

#[test]
fn lambert_w_cases_can_be_specialized_without_evaluating_unreachable_branches() {
    use verin_api::RewritingOperations;
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("z", "Reals")]);
        let z = parse(ctx, "z");
        let sol = solve_with(ctx, "x*exp(x) - z", "x", "inverse")?;
        let set = ctx.solution_set(sol, Default::default())?;
        for (input, expected) in [("0", "FiniteSet(0)"), ("-1/E", "FiniteSet(-1)")] {
            let observed = ctx.substitute(set, &[(z, parse(ctx, input))], Default::default())?;
            assert_eq!(
                observed,
                parse(ctx, expected),
                "{input}: {}",
                text(ctx, observed)
            );
        }
        Ok(())
    });
}
