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
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let answer = solve_with(ctx, "x^2 = 2^x", "x", "auto")?;
        assert_eq!(
            cases_text(ctx, answer),
            "FiniteSet(-2·lambert_w(log(2)/2, 0)/log(2), -2·lambert_w(-log(2)/2, 0)/log(2), \
             -2·lambert_w(-log(2)/2, -1)/log(2))"
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: encloses every root and its residual"]
fn the_roots_of_a_real_square_equal_to_an_exponential_are_enclosed() {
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
fn an_exact_positive_base_can_be_inverted_through_a_quadratic_exponent() {
    use verin_api::RewritingOperations;
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for (equation, roots) in [
            ("4^(2*x^2+2*x) = 8", &["-3/2", "1/2"][..]),
            ("(1/4)^(2*x^2+2*x) = 8", &[][..]),
            ("4^(x^2) = 0", &[][..]),
        ] {
            let answer = solve_with(ctx, equation, "x", "auto")?;
            assert!(
                ctx.is_complete(answer, Default::default())?,
                "{equation}: {}",
                cases_text(ctx, answer)
            );
            let actual = ctx.solution_values(answer, Default::default())?;
            assert_eq!(actual.len(), roots.len(), "{equation}");
            for root in roots {
                assert!(
                    actual.contains(&vec![parse(ctx, root)]),
                    "{equation}: {root}"
                );
            }
        }
        Ok(())
    });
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

fn has_both_angles(equation: &str, angle: &str) {
    use verin_api::RewritingOperations;
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let input = format!("{equation} ∧ 0 <= x ∧ x < 2*pi");
        let answer = solve_with(ctx, &input, "x", "auto")?;
        assert!(
            ctx.is_complete(answer, Default::default())?,
            "{}",
            cases_text(ctx, answer)
        );
        let values = ctx.solution_values(answer, Default::default())?;
        assert_eq!(values.len(), 2);
        for angle in [angle, &format!("2*pi-{angle}")] {
            assert!(
                values.contains(&vec![parse(ctx, angle)]),
                "{angle}: {}",
                cases_text(ctx, answer)
            );
        }
        Ok(())
    });
}

#[test]
fn a_rational_cosine_value_gives_both_real_angles_in_a_closed_window() {
    has_both_angles("4*cos(x) = 1", "arccos(1/4)");
}

#[test]
#[ignore = "slow: encloses the angles of an algebraic number"]
fn an_algebraic_cosine_value_gives_both_real_angles_in_a_closed_window() {
    has_both_angles("cos(x)^2+3*cos(x) = 1", "arccos(sqrt(13)/2-3/2)");
}

#[test]
fn cosine_of_a_general_value_has_two_families() {
    assert_eq!(
        solved("cos(x) - a", "x"),
        "union(ImageSet(2·_0·π + arccos(a), _0), ImageSet(2·_0·π - arccos(a), _0))"
    );
}

#[test]
fn a_sine_square_and_cosine_of_the_same_angle_share_a_kernel() {
    use verin_api::RewritingOperations;
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let answer = solve_with(
            ctx,
            "sin(x)^2 = 2*cos(x)+2 ∧ 0 <= x ∧ x <= 2*pi",
            "x",
            "auto",
        )?;
        assert!(
            ctx.is_complete(answer, Default::default())?,
            "{}",
            cases_text(ctx, answer)
        );
        assert_eq!(
            ctx.solution_values(answer, Default::default())?,
            vec![vec![parse(ctx, "pi")]]
        );
        Ok(())
    });
}

fn solves_like(equation: &str, equivalent: &str) {
    use verin_api::RewritingOperations;

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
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
        Ok(())
    });
}

#[test]
fn a_secant_keeps_its_poles_excluded() {
    solves_like("sec(x) = -4", "cos(x) = -1/4");
}

#[test]
fn a_cosecant_keeps_its_poles_excluded() {
    solves_like("csc(x) = 1/2", "sin(x) = 2");
}

#[test]
fn a_canceled_cosine_keeps_its_poles_excluded() {
    solves_like("(cos(x)^2-cos(x))/cos(x)^2 = 0", "cos(x) = 1");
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
                        ctx.force(ctx.substitute_exact(
                            root[0],
                            &replacement,
                            Default::default(),
                        )?)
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

#[test]
fn reciprocal_exponential_equations_never_return_the_cancelled_zero() {
    use verin_api::RewritingOperations;
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        let result = solve_with(ctx, "a/x + exp(x/2) = 0", "x", "auto")?;
        assert!(
            ctx.is_complete(result, Default::default())?,
            "{}",
            cases_text(ctx, result)
        );
        let set = ctx.solution_set(result, Default::default())?;
        for (parameter, expected) in [("0", "FiniteSet()"), ("-2*E", "FiniteSet(2)")] {
            let selected = ctx.force(ctx.substitute(
                set,
                &[(parse(ctx, "a"), parse(ctx, parameter))],
                Default::default(),
            )?)?;
            assert_eq!(
                selected,
                parse(ctx, expected),
                "{parameter}: {}",
                text(ctx, selected)
            );
        }
        Ok(())
    });
}

#[test]
fn a_reciprocal_exponential_equation_below_the_range_has_no_solution() {
    use verin_api::RewritingOperations;
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        let below_range = solve_with(ctx, "1/x + exp(x/2) = 0 ∧ x != 0", "x", "auto")?;
        assert!(ctx.is_complete(below_range, Default::default())?);
        assert!(
            ctx.solution_values(below_range, Default::default())?
                .is_empty()
        );
        Ok(())
    });
}

fn hyperbolic_roots(rows: &[(&str, usize)]) {
    use verin_api::{RewritingOperations, SimplificationOperations};

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        for &(residual, count) in rows {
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
fn a_real_hyperbolic_sine_has_one_preimage() {
    hyperbolic_roots(&[("sinh(2*x-1)-3/2", 1)]);
}

#[test]
fn a_real_hyperbolic_cosine_has_symmetric_preimages() {
    hyperbolic_roots(&[("cosh(x)-5/4", 2)]);
}

#[test]
fn real_hyperbolic_kernels_respect_their_ranges() {
    hyperbolic_roots(&[("cosh(x)-1", 1), ("cosh(x)-3/4", 0), ("tanh(x)+1", 0)]);
}

#[test]
fn a_real_hyperbolic_tangent_has_one_preimage() {
    hyperbolic_roots(&[("tanh(x)-1/2", 1)]);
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

#[test]
fn a_complex_affine_magnitude_gives_a_circle_or_the_empty_set() {
    use crate::engine::*;
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes")]);
        let none = solve_with(ctx, "abs(3*x+4) = -9", "x", "auto")?;
        assert!(ctx.is_complete(none, Default::default())?);
        assert!(ctx.solution_values(none, Default::default())?.is_empty());

        let circle = solve_with(ctx, "abs(x/2-1/3) = 1", "x", "auto")?;
        assert!(
            ctx.is_complete(circle, Default::default())?,
            "{}",
            cases_text(ctx, circle)
        );
        assert_eq!(
            ctx.solution_is_finite(circle, Default::default())?,
            Truth::False
        );
        let parameters = ctx.solution_introduced_symbols(circle, Default::default())?;
        let general = ctx.solution_general(circle, Default::default())?;
        let [parameter] = parameters.as_slice() else {
            panic!("{}", cases_text(ctx, circle))
        };
        let [row] = general.as_slice() else {
            panic!("{}", cases_text(ctx, circle))
        };
        let [_x, point] = row.as_slice() else {
            panic!("{}", cases_text(ctx, circle))
        };
        let x = parse(ctx, "x");
        let expected = parse(ctx, "1");
        for angle in ["0", "pi/2", "pi", "3*pi/2"] {
            let point = ctx.force(ctx.substitute(
                *point,
                &[(*parameter, parse(ctx, angle))],
                Default::default(),
            )?)?;
            let magnitude = ctx.substitute(
                parse(ctx, "abs(x/2-1/3)"),
                &[(x, point)],
                Default::default(),
            )?;
            let reduced = ctx.force(ctx.simplify(magnitude, Default::default())?)?;
            assert_eq!(reduced, expected, "{angle}: {}", text(ctx, point));
        }
        Ok(())
    });
}

#[test]
fn a_real_function_never_takes_a_nonreal_value() {
    for equation in ["exp(2*x) + exp(x) + 1", "cos(x)^2 + 1"] {
        assert_eq!(
            solved_declared(&[("x", "Reals")], equation, "x"),
            "FiniteSet()",
            "{equation}"
        );
    }
}

#[test]
fn exponentials_without_a_small_common_power_stay_unsolved() {
    let got = solved(
        "exp(x/4) + exp(x/10000000019) + exp(x/10000000033) - 3",
        "x",
    );
    assert!(got.starts_with("solve("), "{got}");
}

/// The quadratic arguments have no finite answer for every integer, so the
/// first factor stays unsolved; the second has one real solution.
fn other_factor_is_solved(factor: &str, solution: &str) {
    let input = format!("(sin(x^2) - sin(x))*({factor})");
    let got = solved_declared(&[("x", "Reals")], &input, "x");
    assert!(got.contains("solve(") && got.contains(solution), "{got}");
}

#[test]
fn a_periodic_attempt_that_fails_leaves_the_other_factor_solvable() {
    other_factor_is_solved("exp(x) - 2", "log(2)");
}

#[test]
#[ignore = "slow: the other factor has a Lambert function"]
fn a_periodic_attempt_that_fails_leaves_a_lambert_factor_solvable() {
    other_factor_is_solved("x + exp(x)", "lambert_w(1");
}
