//! Least and greatest values.

use verin_real_inequalities::{
    BoundReason, Coordinate, Formula, Goal, Limits, Objective, Optimum, Polynomial, Verification,
    beyond, optimize,
};

use crate::support::*;

fn optimum(
    numerator: Polynomial,
    denominator: Polynomial,
    condition: &Formula,
    goal: Goal,
) -> Optimum {
    let count = numerator.variable_count();
    let objective = Objective {
        numerator,
        denominator,
    };
    let limits = Limits::default();
    let found = done(optimize(&objective, condition, count, goal, &limits, &run()).unwrap());
    if let Optimum::Value(optimal) = &found
        && let BoundReason::Refuted(refutation) = &optimal.bound
    {
        let claim = beyond(&objective, condition, &optimal.value, count, goal, &run()).unwrap();
        let checked = refutation
            .check(&claim, count + 1, &limits, &run())
            .unwrap();
        assert_ne!(done(checked), Verification::Invalid);
    }
    found
}

/// Asserts a rational value and whether it is taken.
fn assert_value(found: &Optimum, expected: (i64, i64), taken: bool) {
    let Optimum::Value(found) = found else {
        panic!("{found:?}");
    };
    assert_eq!(
        found.value,
        Coordinate::Rational(rational(expected.0, expected.1))
    );
    assert_eq!(found.attained_at.is_some(), taken);
}

#[test]
#[ignore = "slow: a whole search"]
fn an_algebraic_minimum() {
    let _test = verin_test_support::start();
    // The least value of x^4 + x is the real root -3/(4 · 4^(1/3)) of
    // 256 t^3 + 27, about -0.47247.
    let found = optimum(
        polynomial(&[(1, [4]), (1, [1])]),
        polynomial(&[(1, [0])]),
        &Formula::True,
        Goal::Least,
    );
    let Optimum::Value(found) = found else {
        panic!("{found:?}");
    };
    assert!(found.attained_at.is_some());
    let (lower, upper) = found.value.bounds();
    assert!(lower < &rational(-4724, 10_000));
    assert!(upper > &rational(-4725, 10_000));
    let Coordinate::Algebraic(value) = &found.value else {
        panic!("the value is irrational");
    };
    assert_eq!(value.polynomial().total_degree(), Some(3));
}

#[test]
#[ignore = "slow: a whole search"]
fn a_rational_function_between_its_extremes() {
    let _test = verin_test_support::start();
    let numerator = || polynomial(&[(1, [1])]);
    let denominator = || polynomial(&[(1, [2]), (1, [0])]);
    let everywhere = Formula::True;
    let least = optimum(numerator(), denominator(), &everywhere, Goal::Least);
    assert_value(&least, (-1, 2), true);
    let greatest = optimum(numerator(), denominator(), &everywhere, Goal::Greatest);
    assert_value(&greatest, (1, 2), true);
}

#[test]
fn an_infimum_that_is_only_approached() {
    let _test = verin_test_support::start();
    let denominator = polynomial(&[(1, [2]), (1, [0])]);
    let found = optimum(
        polynomial(&[(1, [0])]),
        denominator,
        &Formula::True,
        Goal::Least,
    );
    assert_value(&found, (0, 1), false);
}

#[test]
fn a_pole_leaves_no_bound() {
    let _test = verin_test_support::start();
    let found = optimum(
        polynomial(&[(1, [0])]),
        polynomial(&[(1, [1])]),
        &Formula::True,
        Goal::Greatest,
    );
    assert_eq!(found, Optimum::Unbounded(None));
}

#[test]
#[ignore = "slow: a whole search"]
fn the_distance_to_a_half_plane() {
    let _test = verin_test_support::start();
    // The least x^2 + y^2 with x + y >= 1 is 1/2, at (1/2, 1/2).
    let found = optimum(
        polynomial(&[(1, [2, 0]), (1, [0, 2])]),
        polynomial(&[(1, [0, 0])]),
        &is(&[(1, [1, 0]), (1, [0, 1]), (-1, [0, 0])], AT_LEAST),
        Goal::Least,
    );
    assert_value(&found, (1, 2), true);
}

#[test]
fn linear_programs() {
    let _test = verin_test_support::start();
    let sum = || polynomial(&[(1, [1, 0]), (1, [0, 1])]);
    let one = || polynomial(&[(1, [0, 0])]);
    let below = |signs| {
        Formula::all(vec![
            is(&[(1, [1, 0]), (-1, [0, 0])], signs),
            is(&[(1, [0, 1]), (-2, [0, 0])], AT_MOST),
        ])
    };
    let closed = optimum(sum(), one(), &below(AT_MOST), Goal::Greatest);
    assert_value(&closed, (3, 1), true);
    let open = optimum(sum(), one(), &below(LESS), Goal::Greatest);
    assert_value(&open, (3, 1), false);
    assert!(matches!(
        optimum(sum(), one(), &below(LESS), Goal::Least),
        Optimum::Unbounded(Some(_))
    ));
    let nothing = Formula::all(vec![
        is(&[(1, [1, 0])], LESS),
        is(&[(1, [1, 0]), (-1, [0, 0])], GREATER),
    ]);
    assert!(matches!(
        optimum(sum(), one(), &nothing, Goal::Least),
        Optimum::Empty(_)
    ));
}

#[test]
fn the_least_value_of_a_parabola() {
    let _test = verin_test_support::start();
    let found = optimum(
        polynomial(&[(1, [2]), (-2, [1])]),
        polynomial(&[(1, [0])]),
        &Formula::True,
        Goal::Least,
    );
    assert_value(&found, (-1, 1), true);
}
