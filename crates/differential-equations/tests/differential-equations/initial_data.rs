use verin_differential_equations::initial_data::{Count, DataAnswer, PointValue, impose};
use verin_differential_equations::solve;

use crate::engine::{Ctx, Error};
use crate::support::{equation, parse, with_ctx, with_solver};

fn imposed(ctx: &Ctx<'_>, left: &str, data: &[(usize, &str, &str)]) -> Result<DataAnswer, Error> {
    let equation = equation(ctx, left);
    let data: Vec<PointValue> = data
        .iter()
        .map(|&(order, at, value)| PointValue {
            order,
            at: parse(ctx, at),
            value: parse(ctx, value),
        })
        .collect();
    with_solver(ctx, |solver| {
        let answer = solve(solver, &equation)?;
        impose(solver, &equation, &answer, &data)
    })
}

#[test]
fn an_initial_value_gives_one_solution() {
    assert_counts(&[("p - y", &[(0, "0", "2")], Count::One)]);
}

#[test]
#[ignore = "slow: five problems"]
fn the_number_of_solutions_is_told() {
    assert_counts(&[
        ("q + y", &[(0, "0", "1"), (1, "0", "0")], Count::One),
        // The point is a regular one of an equation that is singular at 0.
        ("x*p - y", &[(0, "1", "2")], Count::One),
        // Boundary values: one, none, and a line of solutions.
        ("q + y", &[(0, "0", "0"), (0, "pi/2", "1")], Count::One),
        ("q + y", &[(0, "0", "0"), (0, "pi", "1")], Count::None),
        ("q + y", &[(0, "0", "0"), (0, "pi", "0")], Count::Many),
    ]);
}

type Data<'a> = &'a [(usize, &'a str, &'a str)];

fn assert_counts(cases: &[(&str, Data<'_>, Count)]) {
    for &(left, data, expected) in cases {
        with_ctx(|ctx| {
            let found = imposed(ctx, left, data)?;
            assert_eq!(found.count, expected, "{left}, {data:?}: {found:?}");
            Ok(())
        });
    }
}

/// `y' = √y` with `y(0) = 0`: the constant zero, and solutions that leave
/// it. One solution must not be claimed.
#[test]
#[ignore = "slow: a formula of several pieces"]
fn uniqueness_is_not_claimed_where_it_fails() {
    with_ctx(|ctx| {
        let found = imposed(ctx, "p - sqrt(y)", &[(0, "0", "0")])?;
        assert_ne!(found.count, Count::One, "{found:?}");
        assert_ne!(found.count, Count::None, "{found:?}");
        Ok(())
    });
}

/// `y' = y²` with `y(0) = a` has one solution, in one form for `a = 0` and
/// another for other values.
#[test]
fn forms_for_different_parameters_are_not_several_solutions() {
    with_ctx(|ctx| {
        let found = imposed(ctx, "p - y^2", &[(0, "0", "a")])?;
        assert_ne!(found.count, Count::Many, "{found:?}");
        assert_ne!(found.count, Count::None, "{found:?}");
        Ok(())
    });
}

/// `C x²` has none of the solutions with these values, and there is one:
/// `x |x|`.
#[test]
fn solutions_across_a_singular_point_are_not_denied() {
    with_ctx(|ctx| {
        let found = imposed(ctx, "x*p - 2*y", &[(0, "-1", "-1"), (0, "1", "1")])?;
        assert_ne!(found.count, Count::None, "{found:?}");
        Ok(())
    });
}

/// The solution `exp(x³/3) Γ(1/3, x³/3)` and its like have a value at zero
/// that their formula may not have.
#[test]
#[ignore = "slow: an equation with a special function"]
fn a_formula_without_a_value_does_not_contradict_the_data() {
    with_ctx(|ctx| {
        let data = [(0, "0", "0"), (1, "0", "1")];
        let found = imposed(ctx, "q - x^2*p - 2*x*y", &data)?;
        assert_ne!(found.count, Count::None, "{found:?}");
        Ok(())
    });
}
