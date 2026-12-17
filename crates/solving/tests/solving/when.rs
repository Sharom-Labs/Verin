//! `when`: the cases compatible with a condition.
use crate::engine::*;
use crate::support::*;

fn when(input: &str, condition: &str) -> String {
    with_ctx(|ctx| {
        let result = solve_with(ctx, input, "x", "auto")?;
        let condition = parse(ctx, condition);
        let selected = ctx.when(result, condition, WhenOptions::default())?;
        Ok(cases_text(ctx, selected))
    })
}

#[test]
fn a_condition_selects_its_case() {
    assert_eq!(
        when("a*x - 1", "a ≠ 0"),
        "Piecewise((FiniteSet(1/a), a ≠ 0))"
    );
    assert_eq!(when("a*x - 1", "a = 0"), "Piecewise((FiniteSet(), a = 0))");
}

#[test]
fn a_condition_implying_a_case_keeps_only_it() {
    assert_eq!(
        when("a*x - 1", "a > 0"),
        "Piecewise((FiniteSet(1/a), a > 0))"
    );
}

#[test]
fn an_undecided_condition_keeps_every_case_joined() {
    assert_eq!(
        when("a*x - 1", "b = 0"),
        "Piecewise((FiniteSet(1/a), b = 0 ∧ a ≠ 0), (FiniteSet(), b = 0 ∧ a = 0))"
    );
}
