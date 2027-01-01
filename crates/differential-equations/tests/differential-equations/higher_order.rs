use verin_differential_equations::problem::{Kind, Method, Relation};

use crate::support::{answer, assert_general, with_ctx};

#[test]
fn the_order_is_lowered() {
    assert_general(&[
        ("x*q - p^2 - p", Method::MissingUnknown),
        ("y*q - p^2", Method::MissingVariable),
    ]);
}

#[test]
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
