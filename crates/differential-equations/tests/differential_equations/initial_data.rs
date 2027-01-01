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
fn the_number_of_solutions_is_told() {
    type Data = &'static [(usize, &'static str, &'static str)];
    let cases: [(&str, Data, Count); 5] = [
        ("p - y", &[(0, "0", "2")], Count::One),
        ("q + y", &[(0, "0", "1"), (1, "0", "0")], Count::One),
        // Boundary values: one, none, and a line of solutions.
        ("q + y", &[(0, "0", "0"), (0, "pi/2", "1")], Count::One),
        ("q + y", &[(0, "0", "0"), (0, "pi", "1")], Count::None),
        ("q + y", &[(0, "0", "0"), (0, "pi", "0")], Count::Many),
    ];
    for (left, data, expected) in cases {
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
fn uniqueness_is_not_claimed_where_it_fails() {
    with_ctx(|ctx| {
        let found = imposed(ctx, "p - sqrt(y)", &[(0, "0", "0")])?;
        assert_ne!(found.count, Count::One, "{found:?}");
        assert_ne!(found.count, Count::None, "{found:?}");
        Ok(())
    });
}
