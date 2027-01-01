use verin_differential_equations::check::{self, Verdict};
use verin_differential_equations::problem::{Completeness, Kind, Method, Outcome, Relation};

use crate::support::{answer, assert_general, equation, explicit, text, with_ctx, with_solver};

#[test]
fn growth_is_exponential() {
    assert_general(&[("p - y", Method::LinearFirstOrder)]);
}

#[test]
#[ignore = "slow: twelve equations"]
fn each_form_is_solved_by_its_method() {
    assert_general(&[
        ("p + y/x - x^2", Method::LinearFirstOrder),
        ("x*p - a*y", Method::LinearFirstOrder),
        ("p - x*y^2", Method::Bernoulli),
        ("p - x*(1 + y^2)", Method::Separable),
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
fn a_lost_solution_is_kept() {
    assert_singular(&[("p - x*y^2", &["0"])]);
}

#[test]
#[ignore = "slow: two equations with several steps"]
fn lost_solutions_are_kept() {
    assert_singular(&[
        ("p - (y - 1)*(y - 2)", &["1", "2"]),
        ("p - y/x - x^2*y^3", &["0"]),
    ]);
}

fn assert_singular(cases: &[(&str, &[&str])]) {
    with_ctx(|ctx| {
        for &(left, expected) in cases {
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
#[ignore = "slow: all methods for one equation"]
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

/// The lines `y = C x + √(1 + C²)` touch the upper half of the circle only.
#[test]
fn an_envelope_has_one_sign() {
    with_ctx(|ctx| {
        let equation = equation(ctx, "y - x*p - sqrt(1 + p^2)");
        with_solver(ctx, |solver| {
            let upper = check::verify(solver, &equation, &explicit(ctx, "sqrt(1 - x^2)"))?;
            assert!(matches!(upper, Verdict::Holds(_)), "{upper:?}");
            let lower = check::verify(solver, &equation, &explicit(ctx, "-sqrt(1 - x^2)"))?;
            assert!(!matches!(lower, Verdict::Holds(_)), "{lower:?}");
            Ok(())
        })
    });
}

/// `x |x|` solves `x y' = 2 y` and is not `C x²`.
#[test]
fn a_complete_answer_names_where_solutions_can_be_joined() {
    with_ctx(|ctx| {
        let answer = answer(ctx, "x*p - 2*y");
        assert!(
            matches!(&answer.completeness, Completeness::Complete { nonzero }
                if nonzero.iter().any(|e| text(ctx, *e) == "x")),
            "{:?}",
            answer.completeness
        );
        Ok(())
    });
}
