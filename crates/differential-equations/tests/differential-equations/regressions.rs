//! Equations whose answers were wrong, incomplete without saying so, or too
//! slow at some time.

use verin_differential_equations::build;
use verin_differential_equations::problem::{Answer, Completeness, Equation, Family, Kind, Method};
use verin_differential_equations::system::LinearSystem;
use verin_differential_equations::variable_system;

use crate::engine::*;
use crate::numeric::{missed, put_back};
use crate::random::Random;
use crate::support::{answer, equation, parse, text, with_ctx, with_solver};

fn parameters(ctx: &Ctx<'_>, equation: &Equation) -> Vec<Expr> {
    ["a", "b"]
        .map(|name| parse(ctx, name))
        .into_iter()
        .filter(|a| ctx.has_free_symbol(equation.left, *a).unwrap())
        .collect()
}

/// Solves, puts every family back, and asks a complete answer for random
/// data.
fn solved(ctx: &Ctx<'_>, left: &str, points: usize) -> Answer {
    let (equation, answer) = (equation(ctx, left), answer(ctx, left));
    let parameters = parameters(ctx, &equation);
    let mut random = Random(5);
    for family in &answer.families {
        let report = put_back(ctx, &equation, &parameters, family, &mut random, points);
        assert!(report.bad.is_empty(), "{left}: {family:?} {:?}", report.bad);
    }
    let (_, lost) = missed(ctx, &equation, &parameters, &answer, &mut random, points);
    assert!(lost.is_empty(), "{left}: {lost:?}");
    answer
}

fn assert_general(left: &str) {
    with_ctx(|ctx| {
        let answer = solved(ctx, left, 2);
        assert!(answer.has_general(), "{left}: {:?}", answer.attempts);
        Ok(())
    });
}

/// For `b = 0` the solutions are the constants, and the formula for other
/// values does not exist. It was dropped without a word.
#[test]
#[ignore = "slow: an equation solved and put back"]
fn a_parameter_that_must_not_vanish_is_named() {
    with_ctx(|ctx| {
        let answer = solved(ctx, "(x + 3)*p - b*(y + 1)^2", 3);
        let Completeness::Complete { nonzero } = &answer.completeness else {
            panic!("{:?}", answer.attempts);
        };
        assert!(nonzero.contains(&parse(ctx, "b")));
        Ok(())
    });
}

#[test]
#[ignore = "slow: an equation solved and put back"]
fn logistic_growth_has_its_cases() {
    with_ctx(|ctx| {
        let answer = solved(ctx, "p - a*y*(b - y)", 4);
        for condition in ["a = 0", "b = 0"] {
            let condition = parse(ctx, condition);
            let has_case = |family: &Family| family.conditions.contains(&condition);
            assert!(answer.families.iter().any(has_case));
        }
        Ok(())
    });
}

/// The guards of `12/x²` hid the coefficients from every method for
/// rational functions.
#[test]
#[ignore = "slow: an equation solved and put back"]
fn coefficients_with_poles_are_read() {
    assert_general("q - x*p + (4 - 12/x^2)*y");
}

#[test]
#[ignore = "slow: an equation solved and put back"]
fn riccati_coefficients_with_poles_are_read() {
    assert_general("p - x*y - 2*y^2 - 2 + 6/x^2");
}

#[test]
#[ignore = "slow: an equation solved and put back"]
fn a_product_of_solutions_is_written() {
    assert_general("q - (1/x - 3/(16*x^2))*y");
}

/// `sign(y)` has the derivative zero by `y`, and is no constant.
#[test]
#[ignore = "slow: an equation solved and put back"]
fn a_sign_is_not_linear() {
    with_ctx(|ctx| {
        let answer = solved(ctx, "p - sign(y)", 3);
        assert!(
            answer
                .families
                .iter()
                .all(|family| family.method != Method::LinearFirstOrder)
        );
        Ok(())
    });
}

/// Integrals of integrals made the integrator fail, and with it the whole
/// call.
#[test]
#[ignore = "slow: an equation solved and put back"]
fn nested_integrals_are_left_standing() {
    assert_general("q - p - 2*p/(3*x) + 2*y/(3*x) - x");
}

/// The integral in elementary functions has nested roots, in which the
/// solution was not proved. The unevaluated integral is enough.
#[test]
#[ignore = "slow: an equation solved and put back"]
fn an_integral_that_is_not_followed_is_left_standing() {
    assert_general("p + x*y/(x^2 + 1) + (x^2 + (x + 1)*(x^2 + 1))*exp(x)/(x^2 + 1)");
}

/// The curve where two slopes meet is a solution only where it satisfies
/// the equation.
#[test]
#[ignore = "slow: an equation solved and put back"]
fn a_discriminant_gives_singular_solutions() {
    with_ctx(|ctx| {
        let answer = solved(ctx, "p^2 - y^3", 3);
        assert!(
            answer
                .families
                .iter()
                .any(|family| family.kind == Kind::Singular)
        );
        Ok(())
    });
}

/// Operations on an expression whose common denominator is too large are
/// refused before they start.
#[test]
#[ignore = "slow: a long way through the methods"]
fn a_wide_expression_ends_quickly() {
    with_ctx(|ctx| {
        solved(
            ctx,
            "-2*p*x^2*y^2 - 2*p*x*y^2 + p*x*y - 3*p*y*sin(x) - 2*x*y^3 - y^3 - 3*y^2*cos(x) + y^2",
            3,
        );
        Ok(())
    });
}

#[test]
fn the_width_is_estimated_before_the_work() {
    with_ctx(|ctx| {
        equation(ctx, "p");
        let mut sum = String::from("0");
        for index in 1..14 {
            sum += &format!(" + 1/(x + y^{index} + {index})");
        }
        let wide = parse(ctx, &sum);
        let error = build::operation(ctx, "cancel", &[Value::Expr(wide)]).unwrap_err();
        assert_eq!(error.kind, ErrorKind::RewriteNotFound);
        assert_eq!(
            text(ctx, build::rewritten(ctx, "cancel", wide)?),
            text(ctx, wide)
        );
        Ok(())
    });
}

/// A rational solution of a system is found with divisions by parameters,
/// here `x/(1 - b)`.
#[test]
fn a_system_states_where_its_formulas_have_values() {
    with_ctx(|ctx| {
        equation(ctx, "p");
        let system = LinearSystem {
            x: parse(ctx, "x"),
            matrix: vec![vec![parse(ctx, "b/x")]],
            right: vec![parse(ctx, "1")],
            real: true,
        };
        let families = with_solver(ctx, |solver| variable_system::solve(solver, &system))?;
        let wanted = parse(ctx, "b - 1");
        for family in families.unwrap() {
            assert!(family.nonzero.contains(&wanted));
        }
        Ok(())
    });
}

/// The poles of a system are conditions too, not a reason to refuse it.
#[test]
#[ignore = "slow: a system solved"]
fn guarded_entries_of_a_system_are_read() {
    with_ctx(|ctx| {
        equation(ctx, "p");
        let system = LinearSystem {
            x: parse(ctx, "x"),
            matrix: vec![
                vec![parse(ctx, "2/x"), parse(ctx, "0")],
                vec![parse(ctx, "4*x + 2*x^2*(2/x - 2/x)"), parse(ctx, "2/x")],
            ],
            right: vec![parse(ctx, "0"); 2],
            real: true,
        };
        let families = with_solver(ctx, |solver| variable_system::solve(solver, &system))?;
        assert!(families.unwrap().iter().all(|family| family.is_general));
        Ok(())
    });
}
