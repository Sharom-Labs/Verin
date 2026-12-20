//! `method=`: each method changes how, never what; one that does not
//! apply leaves the equations unsolved; an unknown name raises.
use crate::engine::*;
use crate::support::*;

fn with_method(input: &str, unknowns: &str, method: &str) -> String {
    with_ctx(|ctx| {
        let result = solve_with(ctx, input, unknowns, method)?;
        Ok(cases_text(ctx, result))
    })
}

#[test]
fn every_applicable_method_gives_the_same_answer() {
    let linear = "x + y = 3 ∧ x - y = 1";
    assert_eq!(with_method(linear, "x, y", "lu"), "FiniteSet((2, 1))");
    assert_eq!(with_method(linear, "x, y", "gauss"), "FiniteSet((2, 1))");
    assert_eq!(with_method(linear, "x, y", "groebner"), "FiniteSet((2, 1))");
}

#[test]
fn a_method_that_does_not_apply_leaves_the_equations_unsolved() {
    assert_eq!(
        with_method("x^2 - 4", "x", "gauss"),
        "solve((x² - 4 = 0,), (x,))"
    );
    assert_eq!(
        with_method("x^2 - 4", "x", "inverse"),
        "solve((x² - 4 = 0,), (x,))"
    );
}

#[test]
fn an_unknown_method_name_raises() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let e = parse(ctx, "x - 1");
        let error = ctx
            .call_named(
                "solve",
                &[
                    Value::Expr(e),
                    Value::List(vec![Value::Expr(x)]),
                    Value::Text("guass".into()),
                ],
            )
            .unwrap_err();
        assert!(error.message.contains("gauss"), "{}", error.message);
        Ok(())
    });
}

#[test]
fn resultant_discards_roots_at_infinity() {
    // The two leading coefficients vanish at y=0. Neither equation can
    // then hold, despite the resultant being zero.
    assert_eq!(
        with_method("x*y = 1 ∧ x*y = 2", "x, y", "resultant"),
        "FiniteSet()"
    );
}

#[test]
#[ignore = "slow: several resultants and exact lifting of a rational system"]
fn resultant_can_project_a_pair_that_omits_the_first_equation() {
    with_plain_ctx(|ctx| {
        let input = "(x-y)*(x+y-1) = 0 ∧ (x-y)*(x-2) = 0 ∧ (x+y-1)*(y-3) = 0";
        let result = solve_with(ctx, input, "x, y", "resultant")?;
        assert!(
            ctx.is_complete(result, IsCompleteOptions::default())?,
            "{}",
            cases_text(ctx, result)
        );
        let actual = ctx.solution_values(result, Default::default())?;
        let expected = [("1/2", "1/2"), ("3", "3"), ("2", "-1")];
        assert_eq!(actual.len(), expected.len());
        for (x, y) in expected {
            assert!(actual.contains(&vec![parse(ctx, x), parse(ctx, y)]));
        }
        Ok(())
    });
}

#[test]
fn method_lists_allow_independent_blocks_to_use_different_algorithms() {
    with_ctx(|ctx| {
        declare(ctx, &[("y", "Reals")]);
        let x = parse(ctx, "x");
        let y = parse(ctx, "y");
        let input = parse(ctx, "x^2 = 4 ∧ exp(y) = 1");
        let solve = |method: &[&str], method_exclude: &[&str]| {
            ctx.solve(
                input,
                &[x, y],
                SolveOptions {
                    method: Some(method.iter().map(|&name| name.into()).collect()),
                    method_exclude: Some(method_exclude.iter().map(|&name| name.into()).collect()),
                    ..Default::default()
                },
            )
            .and_then(|result| ctx.force(result))
        };
        let first = solve(&["inverse", "polynomial"], &[])?;
        let reordered = solve(&["polynomial", "inverse", "polynomial"], &[])?;
        assert_eq!(
            ctx.solution_set(first, Default::default())?,
            parse(ctx, "FiniteSet((-2,0),(2,0))")
        );
        assert_eq!(first, reordered);
        assert!(!ctx.is_complete(
            solve(&["inverse", "polynomial"], &["polynomial"])?,
            Default::default()
        )?);
        Ok(())
    });
}
