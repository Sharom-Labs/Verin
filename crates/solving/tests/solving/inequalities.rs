//! Real sign cells use exact algebraic cuts, including common roots and
//! unlike roots where rounded approximations could coincide.
use crate::{engine::SolvingOperations, support::*};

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
fn rational_sign_cells_exclude_poles_and_preserve_closed_endpoints() {
    use crate::engine::NodeView;

    for (inequality, interval) in [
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
fn an_everywhere_true_on_its_domain_constraint_still_excludes_the_pole() {
    use crate::engine::NodeView;

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let expected = [
            parse(ctx, "Interval(-infinity, 0, true, true)"),
            parse(ctx, "Interval(0, infinity, true, true)"),
        ];
        for input in ["1/x ∈ Reals", "1/x^2 > 0", "log(x) ∈ Complexes"] {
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
fn closed_order_qualifiers_decide_exact_candidates_without_symbolic_cases() {
    for (statement, expected) in [
        ("x = 12 + 5/x ∧ x > 0", "6 + sqrt(41)"),
        ("2*(1-2*x)/(x-1)^2 = 1 ∧ x < 0", "-1 - sqrt(2)"),
        ("log(x)^2/2 = 100000 ∧ x >= 1", "exp(200*sqrt(5))"),
        (
            // The rational bound is strictly below sqrt(2), but rounds to
            // the same machine number.
            "x^2 = 2 ∧ x <= 1414213562373095048801688724/1000000000000000000000000000",
            "-sqrt(2)",
        ),
    ] {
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
