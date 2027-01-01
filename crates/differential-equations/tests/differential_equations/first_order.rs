use verin_differential_equations::problem::{Kind, Method, Outcome, Relation};

use crate::support::{answer, assert_general, text, with_ctx};

#[test]
fn each_form_is_solved_by_its_method() {
    assert_general(&[
        ("p - y", Method::LinearFirstOrder),
        ("p + y/x - x^2", Method::LinearFirstOrder),
        ("x*p - a*y", Method::LinearFirstOrder),
        ("p - x*y^2", Method::Separable),
        ("p - 1 - y^2", Method::Separable),
        ("p - y/x - x^2*y^3", Method::Bernoulli),
        ("p - (x^2 + y^2)/(x*y)", Method::Bernoulli),
        ("p - (x + y)/(x - y)", Method::Homogeneous),
        ("p - (x + y)^2", Method::AffineArgument),
        ("p - (x + y - 3)/(x - y + 1)", Method::ShiftedHomogeneous),
        ("2*x*y + 3 + (x^2 + 4*y)*p", Method::Exact),
        ("x*p + p^2 - y", Method::Clairaut),
    ]);
}

#[test]
fn lagrange_gives_a_curve() {
    with_ctx(|ctx| {
        let answer = answer(ctx, "2*x*p + p^2 - y");
        assert!(
            answer.families.iter().any(|family| {
                family.method == Method::Lagrange
                    && matches!(family.relation, Relation::Parametric { .. })
            }),
            "{:?}",
            answer.attempts
        );
        Ok(())
    });
}

/// Dividing by the right side loses its zeros; they are given beside the
/// general family.
#[test]
fn lost_solutions_are_kept() {
    with_ctx(|ctx| {
        let cases: [(&str, &[&str]); 2] = [("p - y*(1 - y)", &["0", "1"]), ("p - x*y^2", &["0"])];
        for (left, expected) in cases {
            let answer = answer(ctx, left);
            for value in expected {
                assert!(
                    answer.families.iter().any(|family| {
                        family.kind == Kind::Singular
                            && matches!(family.relation, Relation::Explicit(y)
                                if text(ctx, y) == *value)
                    }),
                    "{left}: {value}, {:?}",
                    answer.families
                );
            }
        }
        Ok(())
    });
}

#[test]
fn the_envelope_of_clairauts_lines_is_singular() {
    with_ctx(|ctx| {
        let answer = answer(ctx, "x*p + p^2 - y");
        assert!(
            answer
                .families
                .iter()
                .any(|family| family.kind == Kind::Singular),
            "{:?}",
            answer.families
        );
        Ok(())
    });
}

/// `y' = x + y²` leads to Airy's equation: nothing is claimed.
#[test]
fn an_unsolved_equation_says_what_was_tried() {
    with_ctx(|ctx| {
        let answer = answer(ctx, "p - x - y^2");
        assert!(!answer.is_solved());
        assert!(answer.attempts.iter().any(|attempt| {
            attempt.method == Method::Riccati && matches!(attempt.outcome, Outcome::NotFound(_))
        }));
        Ok(())
    });
}
