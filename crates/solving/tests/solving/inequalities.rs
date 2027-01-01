//! Real sign cells use exact algebraic cuts, including common roots and
//! unlike roots where rounded approximations could coincide.
use crate::{
    engine::{RewritingOperations, SolvingOperations},
    support::*,
};

#[test]
fn a_bounded_window_of_a_periodic_family_checks_both_endpoints() {
    use verin_api::RewritingOperations;

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for (input, expected) in [
            ("sin(x) = 0 ∧ x >= 0 ∧ x < 2*pi", ["0", "pi"]),
            ("cos(x) = -1 ∧ x >= -pi ∧ x <= pi", ["-pi", "pi"]),
        ] {
            let answer = solve_with(ctx, input, "x", "auto")?;
            assert!(ctx.is_complete(answer, Default::default())?, "{input}");
            let roots = ctx.solution_values(answer, Default::default())?;
            assert_eq!(roots.len(), expected.len(), "{input}");
            for root in expected {
                assert!(roots.contains(&vec![parse(ctx, root)]), "{input}: {root}");
            }
        }
        Ok(())
    });
}

#[test]
fn a_shared_irrational_cut_can_be_an_isolated_solution() {
    assert_eq!(
        solved_declared(&[("x", "Reals")], "x^2 <= 2 ∧ 2*x^2 >= 4 ∧ x > 0", "x",),
        "FiniteSet(√2)"
    );
}

#[test]
#[ignore = "slow: high-precision separation of very close irrational cuts"]
fn distinct_close_cuts_are_not_merged() {
    use crate::engine::NodeView;

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let result = solve_with(
            ctx,
            "x^2 > 2 ∧ x^2 <= 200000000000000000001/100000000000000000000 ∧ x > 0",
            "x",
            "auto",
        )?;
        let symbols = ctx.solution_introduced_symbols(result, Default::default())?;
        let [s] = symbols.as_slice() else {
            panic!(
                "expected one nonempty interval: {}",
                cases_text(ctx, result)
            );
        };
        let NodeView::Symbol(s) = ctx.view(*s)? else {
            unreachable!()
        };
        let domain = ctx.symbol_definition(s)?.domain.unwrap();
        assert_eq!(
            domain,
            parse(
                ctx,
                "Interval(sqrt(2), sqrt(200000000000000000001/100000000000000000000), true, false)"
            )
        );
        Ok(())
    });
}

#[test]
fn real_magnitude_equation_has_both_exact_roots() {
    use crate::engine::{SolveOptions, Truth};

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let declared = solve_with(ctx, "7 = abs(2*x - 3)", "x", "auto")?;
        let residual = solve_with(ctx, "21 - 3*abs(2*x - 3) = 0", "x", "auto")?;
        let y = parse(ctx, "y");
        let requested = ctx.solve(
            parse(ctx, "abs(2*y - 3) = 7"),
            &[y],
            SolveOptions {
                domain: Some(vec![(y, parse(ctx, "Reals"))]),
                ..Default::default()
            },
        )?;
        for solution in [declared, residual, requested] {
            let roots = ctx.solution_values(solution, Default::default())?;
            assert_eq!(roots.len(), 2);
            assert!(roots.contains(&vec![parse(ctx, "-2")]));
            assert!(roots.contains(&vec![parse(ctx, "5")]));
        }
        let complex_circle = solve_with(ctx, "abs(z) = 2", "z", "auto")?;
        assert_ne!(
            ctx.solution_is_finite(complex_circle, Default::default())?,
            Truth::True,
            "the complex circle is not a pair of real roots"
        );
        Ok(())
    });
}

#[test]
fn rational_sign_cells_exclude_poles_and_preserve_closed_endpoints() {
    use crate::engine::NodeView;

    for (inequality, interval) in [
        ("abs(x - 3) < 4", "Interval(-1, 7, true, true)"),
        ("4 >= abs(x - 3)", "Interval(-1, 7, false, false)"),
        ("1/x + x^2 < 0", "Interval(-1, 0, true, true)"),
        (
            "1/(1 + 1/(x - 1)) >= 0 ∧ x >= 0 ∧ x <= 2",
            "Interval(1, 2, true, false)",
        ),
    ] {
        with_ctx(|ctx| {
            declare(ctx, &[("x", "Reals")]);
            let solution = solve_with(ctx, inequality, "x", "auto")?;
            let symbols = ctx.solution_introduced_symbols(solution, Default::default())?;
            let [parameter] = symbols.as_slice() else {
                panic!(
                    "expected one interval for {inequality}: {}",
                    cases_text(ctx, solution)
                );
            };
            let NodeView::Symbol(id) = ctx.view(*parameter)? else {
                unreachable!()
            };
            assert_eq!(
                ctx.symbol_definition(id)?.domain,
                Some(parse(ctx, interval))
            );
            assert_eq!(
                ctx.solution_general(solution, Default::default())?,
                vec![vec![parse(ctx, "x"), *parameter]],
            );
            Ok(())
        });
    }
}

#[test]
fn real_exponential_order_keeps_the_orientation_and_the_exact_endpoint() {
    use crate::engine::NodeView;
    use verin_api::RewritingOperations;

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for (inequality, interval) in [
            ("exp(x) < exp(3) ∧ x >= 0", "Interval(0, 3, false, true)"),
            (
                "exp(3) >= exp(5-2*x) ∧ x < 3",
                "Interval(1, 3, false, true)",
            ),
        ] {
            let answer = solve_with(ctx, inequality, "x", "auto")?;
            assert!(
                ctx.is_complete(answer, Default::default())?,
                "{inequality}: {}",
                cases_text(ctx, answer)
            );
            let symbols = ctx.solution_introduced_symbols(answer, Default::default())?;
            let [parameter] = symbols.as_slice() else {
                panic!("{inequality}: expected one interval")
            };
            let NodeView::Symbol(id) = ctx.view(*parameter)? else {
                unreachable!()
            };
            assert_eq!(
                ctx.symbol_definition(id)?.domain,
                Some(parse(ctx, interval)),
                "{inequality}"
            );
        }
        Ok(())
    });
}

#[test]
fn an_everywhere_true_on_its_domain_constraint_still_excludes_the_pole() {
    use crate::engine::NodeView;

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let expected = [
            parse(ctx, "Interval(-infinity, 0, true, true)"),
            parse(ctx, "Interval(0, infinity, true, true)"),
        ];
        for input in [
            "1/x ∈ Reals",
            "1/x^2 > 0",
            "abs(1/x) >= 0",
            "log(x) ∈ Complexes",
        ] {
            let result = solve_with(ctx, input, "x", "auto")?;
            let domains = ctx
                .solution_introduced_symbols(result, Default::default())?
                .into_iter()
                .map(|parameter| {
                    let NodeView::Symbol(id) = ctx.view(parameter)? else {
                        unreachable!()
                    };
                    Ok(ctx.symbol_definition(id)?.domain)
                })
                .collect::<Result<Vec<_>, crate::engine::Error>>()?;
            assert_eq!(domains.len(), expected.len(), "{input}");
            assert!(
                expected
                    .iter()
                    .all(|&interval| domains.contains(&Some(interval))),
                "{input}"
            );
        }
        Ok(())
    });
}

#[test]
fn order_filter_returns_the_defined_indexed_root_without_a_guard() {
    use crate::engine::AlgebraicNumbersOperations;

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let result = solve_with(ctx, "x^4 - x^2 - 5 = 0 ∧ x > 0", "x", "auto")?;
        let expected = ctx.to_root(parse(ctx, "sqrt((1 + sqrt(21))/2)"), Default::default())?;
        assert_eq!(
            ctx.solution_general(result, Default::default())?,
            vec![vec![parse(ctx, "x"), expected]],
        );
        Ok(())
    });
}

#[test]
fn closed_order_qualifiers_decide_quadratic_candidates() {
    assert_closed_solutions(&[
        ("x = 12 + 5/x ∧ x > 0", "6 + sqrt(41)"),
        ("2*(1-2*x)/(x-1)^2 = 1 ∧ x < 0", "-1 - sqrt(2)"),
    ]);
}

#[test]
fn closed_order_qualifiers_decide_an_exponential_candidate() {
    assert_closed_solutions(&[("log(x)^2/2 = 100000 ∧ x >= 1", "exp(200*sqrt(5))")]);
}

#[test]
fn closed_order_qualifiers_separate_a_bound_that_rounds_to_the_candidate() {
    assert_closed_solutions(&[(
        // The rational bound is strictly below sqrt(2), but rounds to
        // the same machine number.
        "x^2 = 2 ∧ x <= 1414213562373095048801688724/1000000000000000000000000000",
        "-sqrt(2)",
    )]);
}

fn nested_magnitudes(input: &str, expected: &[&str]) {
    use verin_api::RewritingOperations;

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let result = solve_with(ctx, input, "x", "auto")?;
        assert!(ctx.is_complete(result, Default::default())?, "{input}");
        let roots = ctx.solution_values(result, Default::default())?;
        assert_eq!(roots.len(), expected.len(), "{input}");
        for root in expected {
            assert!(roots.contains(&vec![parse(ctx, root)]), "{input}: {root}");
        }
        Ok(())
    });
}

#[test]
fn nested_real_magnitudes_include_their_minimum_for_a_closed_bound() {
    nested_magnitudes("abs(2*abs(x)-1)+abs(x) <= 1/2", &["-1/2", "1/2"]);
}

#[test]
fn nested_real_magnitudes_exclude_their_minimum_for_an_open_bound() {
    nested_magnitudes("abs(2*abs(x)-1)+abs(x) < 1/2", &[]);
}

/// Each statement in `x` has exactly the expected real solution.
fn assert_closed_solutions(cases: &[(&str, &str)]) {
    for &(statement, expected) in cases {
        with_ctx(|ctx| {
            declare(ctx, &[("x", "Reals")]);
            let result = solve_with(ctx, statement, "x", "auto")?;
            assert_eq!(
                ctx.solution_general(result, Default::default())?,
                vec![vec![parse(ctx, "x"), parse(ctx, expected)]],
                "{statement}",
            );
            Ok(())
        });
    }
}

#[test]
fn a_real_magnitude_bound_filters_complex_roots_without_changing_their_domain() {
    with_ctx(|ctx| {
        for (expression, expected) in [
            ("z^2 + 1 = 0 ∧ abs(z) < 2", &["I", "-I"][..]),
            ("z^2 + 1 = 0 ∧ abs(z) < 1", &[]),
        ] {
            let result = solve_with(ctx, expression, "z", "auto")?;
            assert!(ctx.is_complete(result, Default::default())?);
            let roots = ctx.solution_values(result, Default::default())?;
            assert_eq!(roots.len(), expected.len());
            for root in expected {
                assert!(roots.contains(&vec![parse(ctx, root)]));
            }
        }
        Ok(())
    });
}

#[test]
fn order_on_a_compound_operand_tests_its_reality_at_complex_candidates() {
    with_ctx(|ctx| {
        let retained = solve_with(ctx, "z^2 + 1 = 0 ∧ z^2 < 0", "z", "auto")?;
        let rejected = solve_with(ctx, "z^2 + 1 = 0 ∧ z^2 > 0", "z", "auto")?;
        assert!(ctx.is_complete(retained, Default::default())?);
        assert!(ctx.is_complete(rejected, Default::default())?);
        let roots = ctx.solution_values(retained, Default::default())?;
        assert_eq!(roots.len(), 2);
        assert!(roots.contains(&vec![parse(ctx, "I")]));
        assert!(roots.contains(&vec![parse(ctx, "-I")]));
        assert!(
            ctx.solution_values(rejected, Default::default())?
                .is_empty()
        );
        Ok(())
    });
}
