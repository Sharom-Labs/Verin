//! One function of the unknown, inverted with every branch.
use crate::support::*;
use verin_api::SolvingOperations;

#[test]
fn sine_zero_is_a_family_over_the_integers() {
    assert_eq!(solved("sin(x)", "x"), "ImageSet(_0·π, _0)");
}

#[test]
fn equal_trigonometric_values_give_complete_periodic_families() {
    use crate::engine::Truth;
    use verin_api::RewritingOperations;

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for equation in ["cos(2*x) = cos(x)", "sin(9*x-pi/3) = sin(7*x-pi/3)"] {
            let answer = solve_with(ctx, equation, "x", "auto")?;
            assert!(ctx.is_complete(answer, Default::default())?, "{equation}");
            assert_eq!(
                ctx.solution_is_finite(answer, Default::default())?,
                Truth::False,
                "{equation}"
            );
        }
        Ok(())
    });
}

#[test]
fn a_complex_exponential_has_every_logarithm() {
    assert_eq!(
        solved("exp(x) - a", "x"),
        "Piecewise((ImageSet(2·_0·π·ⅈ + log(a), _0), a ≠ 0), (FiniteSet(), a = 0))"
    );
}

#[test]
fn a_real_square_equal_to_an_exponential_has_both_signs_of_preimage() {
    use crate::engine::*;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let answer = solve_with(ctx, "x^2 = 2^x", "x", "auto")?;
        assert!(
            ctx.is_complete(answer, Default::default())?,
            "{}",
            cases_text(ctx, answer)
        );
        let roots = ctx.solution_values(answer, Default::default())?;
        assert_eq!(roots.len(), 3);
        let rational = |k| Rational::from_integer(Integer::from_i64(k));
        let intervals = [(-2, 0), (1, 3), (3, 5)];
        let mut covered = [false; 3];
        for values in roots {
            let root = values[0];
            let interval = |expr| -> Result<(Rational, Rational), Error> {
                Ok(match evaluate_closed(ctx, expr, 64)? {
                    ClosedEvaluation::Real(RealComponent::Exact(q)) => (q.clone(), q),
                    ClosedEvaluation::Real(RealComponent::Enclosed(ball)) => ball.enclosure(),
                    _ => panic!("not a closed real value: {}", text(ctx, expr)),
                })
            };
            let (lower, upper) = interval(root)?;
            let i = intervals
                .iter()
                .position(|&(l, r)| rational(l) < lower && upper < rational(r))
                .expect("one of the three real root intervals");
            assert!(!covered[i]);
            covered[i] = true;
            let residual = ctx.substitute(
                parse(ctx, "x^2-2^x"),
                &[(parse(ctx, "x"), root)],
                Default::default(),
            )?;
            let (lo, hi) = interval(residual)?;
            assert!(lo.signum() <= 0 && hi.signum() >= 0, "{}", text(ctx, root));
        }
        assert_eq!(covered, [true; 3]);
        Ok(())
    });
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
fn reciprocal_trigonometric_kernels_keep_their_poles_excluded() {
    use verin_api::RewritingOperations;

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for (equation, equivalent) in [
            ("sec(x) = -4", "cos(x) = -1/4"),
            ("csc(x) = 1/2", "sin(x) = 2"),
            ("(cos(x)^2-cos(x))/cos(x)^2 = 0", "cos(x) = 1"),
        ] {
            let answer = solve_with(ctx, equation, "x", "auto")?;
            assert!(
                ctx.is_complete(answer, Default::default())?,
                "{equation}: {}",
                cases_text(ctx, answer)
            );
            let expectation = solve_with(ctx, equivalent, "x", "auto")?;
            assert_eq!(
                cases_text(ctx, answer),
                cases_text(ctx, expectation),
                "{equation}"
            );
        }
        Ok(())
    });
}

#[test]
fn real_affine_exponential_sums_preserve_the_lambert_range_and_pullback() {
    use verin_api::RewritingOperations;
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let absent = solve_with(ctx, "5*x - 1 + 3*exp(2-7*x) = 0", "x", "auto")?;
        assert!(
            ctx.is_complete(absent, Default::default())?,
            "{}",
            cases_text(ctx, absent)
        );
        assert!(ctx.solution_values(absent, Default::default())?.is_empty());
        let found = solve_with(ctx, "2*x - 2 - 2*exp(2-x) = 0", "x", "auto")?;
        assert!(
            ctx.is_complete(found, Default::default())?,
            "{}",
            cases_text(ctx, found)
        );
        assert_eq!(
            ctx.solution_values(found, Default::default())?,
            vec![vec![parse(ctx, "2")]]
        );
        Ok(())
    });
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

#[test]
fn real_hyperbolic_kernels_respect_their_ranges_and_symmetric_preimages() {
    use verin_api::{RewritingOperations, SimplificationOperations};

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        for (residual, count) in [
            ("sinh(2*x-1)-3/2", 1),
            ("cosh(x)-5/4", 2),
            ("cosh(x)-1", 1),
            ("cosh(x)-3/4", 0),
            ("tanh(x)-1/2", 1),
            ("tanh(x)+1", 0),
        ] {
            let result = solve_with(ctx, residual, "x", "auto")?;
            assert!(ctx.is_complete(result, Default::default())?, "{residual}");
            let values = ctx.solution_values(result, Default::default())?;
            assert_eq!(values.len(), count, "{residual}");
            let equation = parse(ctx, residual);
            for tuple in values {
                let value = ctx.substitute(equation, &[(x, tuple[0])], Default::default())?;
                assert_eq!(
                    ctx.force(ctx.simplify(value, Default::default())?)?,
                    parse(ctx, "0"),
                    "{residual}"
                );
            }
        }
        Ok(())
    });
}

#[test]
fn neither_endpoint_of_the_real_tanh_range_is_a_complex_preimage() {
    use verin_api::RewritingOperations;

    with_ctx(|ctx| {
        for residual in ["tanh(z)-1", "tanh(z)+1"] {
            let result = solve_with(ctx, residual, "z", "auto")?;
            assert!(ctx.is_complete(result, Default::default())?);
            assert!(ctx.solution_values(result, Default::default())?.is_empty());
        }
        Ok(())
    });
}
