use verin_differential_equations::problem::{Kind, Method, Outcome};

use crate::support::{answer, assert_general, with_ctx};

#[test]
fn linear_equations_are_solved() {
    assert_general(&[
        ("q - 3*p + 2*y", Method::ConstantCoefficients),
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
