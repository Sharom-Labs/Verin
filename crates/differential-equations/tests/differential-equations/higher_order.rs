use verin_differential_equations::problem::{Kind, Method, Relation};

use crate::support::{answer, assert_general, with_ctx};

#[test]
fn an_equation_without_the_unknown_is_lowered() {
    assert_general(&[("q - p^2", Method::MissingUnknown)]);
}

#[test]
#[ignore = "slow: two equations with several steps"]
fn the_order_is_lowered() {
    assert_general(&[
        ("x*q - p^2 - p", Method::MissingUnknown),
        ("y*q - p^2", Method::MissingVariable),
    ]);
}

#[test]
#[ignore = "slow: all methods for one equation"]
fn constant_solutions_of_an_autonomous_equation_are_kept() {
    with_ctx(|ctx| {
        // y'' = y³ - y rests at -1, 0, and 1.
        let answer = answer(ctx, "q - y^3 + y");
        let constant = answer
            .families
            .iter()
            .filter(|family| {
                family.kind == Kind::Particular && matches!(family.relation, Relation::Explicit(_))
            })
            .count();
        assert!(constant >= 3, "{:?}", answer.families);
        Ok(())
    });
}
