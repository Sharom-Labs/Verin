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
