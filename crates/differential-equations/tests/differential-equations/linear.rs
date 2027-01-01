use verin_differential_equations::problem::{Completeness, Kind, Method, Outcome, Relation};

use crate::support::{answer, assert_general, text, with_ctx};

#[test]
fn a_linear_equation_is_solved() {
    assert_general(&[("q - 3*p + 2*y", Method::ConstantCoefficients)]);
}

#[test]
#[ignore = "slow: eleven equations"]
fn linear_equations_are_solved() {
    assert_general(&[
        ("q + 2*p + y", Method::ConstantCoefficients),
        ("q + 2*p + 5*y", Method::ConstantCoefficients),
        ("q - 2*y", Method::ConstantCoefficients),
        ("r - y", Method::ConstantCoefficients),
        ("q + y - x^2", Method::ConstantCoefficients),
        ("q - y - exp(x)", Method::ConstantCoefficients),
        ("x^2*q + x*p - 4*y", Method::Euler),
        ("x^2*q + x*p + y", Method::Euler),
        ("x^2*q - x*p + y", Method::Euler),
        (
            "x^2*q - (x^2 + 2*x)*p + (x + 2)*y",
            Method::RationalCoefficients,
        ),
        ("q - (1/x - 3/(16*x^2))*y", Method::Kovacic),
    ]);
}

/// Each sign of a parameter has its own real form.
#[test]
#[ignore = "slow: two families"]
fn an_unknown_sign_gives_two_families() {
    with_ctx(|ctx| {
        let answer = answer(ctx, "q - a*y");
        let general: Vec<_> = answer
            .families
            .iter()
            .filter(|family| family.kind == Kind::General)
            .collect();
        assert_eq!(general.len(), 2, "{:?}", answer.families);
        assert!(general.iter().all(|family| !family.conditions.is_empty()));
        Ok(())
    });
}

#[test]
#[ignore = "slow: all methods for one equation"]
fn airys_equation_is_proved_to_have_no_such_solution() {
    with_ctx(|ctx| {
        let answer = answer(ctx, "q - x*y");
        assert!(
            answer
                .attempts
                .iter()
                .any(|attempt| matches!(attempt.outcome, Outcome::NoneExists(_))),
            "{:?}",
            answer.attempts
        );
        Ok(())
    });
}

/// `x exp(x²/2)` solves `y'' = (x² + a) y` for `a = 3`.
#[test]
#[ignore = "slow: all methods for one equation"]
fn nothing_is_denied_for_special_parameters() {
    with_ctx(|ctx| {
        let answer = answer(ctx, "q - (x^2 + a)*y");
        assert!(
            !answer
                .attempts
                .iter()
                .any(|attempt| matches!(attempt.outcome, Outcome::NoneExists(_))),
            "{:?}",
            answer.attempts
        );
        Ok(())
    });
}

/// `y''' = 2 y` has oscillating real solutions. A family with complex roots
/// and real constants must not pass for all of them.
#[test]
#[ignore = "slow: all methods for one equation"]
fn complex_roots_are_not_given_real_constants() {
    with_ctx(|ctx| {
        let answer = answer(ctx, "r - 2*y");
        if matches!(answer.completeness, Completeness::Complete { .. }) {
            assert!(
                answer.families.iter().any(|family| {
                    matches!(family.relation, Relation::Explicit(y)
                        if text(ctx, y).contains("sin"))
                }),
                "{:?}",
                answer.families
            );
        }
        Ok(())
    });
}
