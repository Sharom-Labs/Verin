//! A region no method handles holds the unevaluated `solve(...)`; nothing
//! raises, and the solution is not complete.
use crate::support::*;

#[test]
fn a_transcendental_equation_is_unsolved() {
    assert_eq!(solved("x - cos(x)", "x"), "solve((x - cos(x) = 0,), (x,))");
    assert!(!complete("x - cos(x)", "x"));
}

#[test]
#[ignore = "slow: factoring, then every factor solved and checked for definedness"]
fn known_solutions_join_the_unsolved_rest() {
    assert_eq!(
        solved("x*cos(x) - x^2", "x"),
        "union(FiniteSet(0), solve((x - cos(x) = 0,), (x,)))"
    );
    assert!(!complete("x*cos(x) - x^2", "x"));
}

#[test]
fn a_total_trigonometric_product_keeps_its_periodic_family() {
    use verin_api::{RewritingOperations, SolvingOperations};

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let product = solve_with(ctx, "2*sin(x)^2 - 5*sin(x) + 3 = 0", "x", "auto")?;
        assert!(
            ctx.is_complete(product, Default::default())?,
            "{}",
            cases_text(ctx, product)
        );
        let parameters = ctx.solution_introduced_symbols(product, Default::default())?;
        let [parameter] = parameters.as_slice() else {
            panic!("expected one integer parameter")
        };
        let crate::engine::NodeView::Symbol(id) = ctx.view(*parameter)? else {
            unreachable!()
        };
        assert_eq!(
            ctx.symbol_definition(id)?.domain,
            Some(parse(ctx, "Integers"))
        );
        let expected = ctx.substitute(
            parse(ctx, "pi/2 + 2*pi*n"),
            &[(parse(ctx, "n"), *parameter)],
            Default::default(),
        )?;
        assert_eq!(
            ctx.solution_general(product, Default::default())?,
            vec![vec![parse(ctx, "x"), expected]]
        );
        Ok(())
    });
}

#[test]
fn a_solved_answer_is_complete() {
    assert!(complete("x^2 - 4", "x"));
    assert!(complete("a*x - 1", "x"));
}

#[test]
fn invalid_input_still_raises() {
    with_ctx(|ctx| {
        assert!(solve_with(ctx, "x > 1", "x", "auto").is_err());
        assert!(solve_with(ctx, "x + y", "", "auto").is_err());
        assert!(solve_with(ctx, "x + 1", "x + 1", "auto").is_err());
        Ok(())
    });
}

#[test]
fn one_symbol_needs_no_unknowns() {
    with_ctx(|ctx| {
        let result = solve_with(ctx, "x^2 - 9", "", "auto")?;
        assert_eq!(cases_text(ctx, result), "FiniteSet(-3, 3)");
        Ok(())
    });
}

#[test]
fn a_zero_of_one_factor_is_no_solution_where_another_is_undefined() {
    // At 1 ± √2 the logarithm is that of zero, though the value as built
    // shows it only after expansion. Its own zeros have x² - 2x - 1 = 1.
    use crate::engine::*;
    with_ctx(|ctx| {
        let answer = solve_with(ctx, "(x^2 - 2*x - 1)*log(x^2 - 2*x - 1)", "x", "auto")?;
        let values = ctx.solution_values(answer, Default::default())?;
        assert_eq!(values.len(), 2, "{}", cases_text(ctx, answer));
        for root in ["1 - sqrt(3)", "1 + sqrt(3)"] {
            assert!(
                values.contains(&vec![parse(ctx, root)]),
                "missing {root}: {}",
                cases_text(ctx, answer)
            );
        }
        Ok(())
    });
}

#[test]
fn an_unsolved_factor_keeps_the_domain_of_the_whole_product() {
    // sin(x) = x holds at 0, where log(x) is undefined: the unsolved part
    // is the whole equation, not the factor's.
    let got = solved_declared(&[("x", "Reals")], "(sin(x) - x)*log(x)", "x");
    assert!(got.contains("log(x)"), "{got}");
}

#[test]
fn a_condition_on_an_unknown_stays_inside_the_unsolved_call() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let equation = parse(ctx, "x/x - cos(x)");
        let tuple = |e| ctx.construct_builtin(crate::engine::BuiltinFunction::Tuple, &[e]);
        let solve = ctx.registry().function("solve").unwrap();
        let call = ctx.construct(solve, &[tuple(equation)?, tuple(x)?])?;
        let crate::engine::NodeView::Call { arguments, .. } = ctx.view(call)? else {
            panic!("x is bound: no condition on it holds outside")
        };
        assert_eq!(arguments, &[tuple(equation)?, tuple(x)?]);
        Ok(())
    });
}
