//! Linear inequalities.

use verin_real_inequalities::{Coordinate, Formula, Limits, Outcome, Reason, project_linear};

use crate::support::*;

#[test]
fn multipliers_refute_a_strict_system() {
    let _test = verin_test_support::start();
    // x + y > 2 with x <= 1 and y <= 1: the sum of all three is 0 > 0.
    let system = Formula::all(vec![
        is(&[(1, [1, 0]), (1, [0, 1]), (-2, [0, 0])], GREATER),
        is(&[(1, [1, 0]), (-1, [0, 0])], AT_MOST),
        is(&[(1, [0, 1]), (-1, [0, 0])], AT_MOST),
    ]);
    assert!(matches!(refutation(&system, 2).reason(), Reason::Linear(_)));
}

#[test]
fn a_forced_zero_contradicts_an_inequation() {
    let _test = verin_test_support::start();
    // x >= 0, y >= 0, and x + y <= 0 force x = 0.
    let mut parts = vec![
        is(&[(1, [1, 0])], AT_LEAST),
        is(&[(1, [0, 1])], AT_LEAST),
        is(&[(1, [1, 0]), (1, [0, 1])], AT_MOST),
    ];
    solution(&Formula::all(parts.clone()), 2);
    parts.push(is(&[(1, [1, 0])], UNEQUAL));
    // x >= 0 and x != 0 are joined to x > 0; ask about 2 x - y as well, which
    // isn't joined with anything.
    refutation(&Formula::all(parts.clone()), 2);
    parts.pop();
    parts.push(is(&[(2, [1, 0]), (-1, [0, 1])], UNEQUAL));
    refutation(&Formula::all(parts), 2);
}

#[test]
fn a_point_avoids_every_excluded_line() {
    let _test = verin_test_support::start();
    // The open triangle without three lines that meet at its center.
    let system = Formula::all(vec![
        is(&[(1, [1, 0])], GREATER),
        is(&[(1, [0, 1])], GREATER),
        is(&[(1, [1, 0]), (1, [0, 1]), (-1, [0, 0])], LESS),
        is(&[(1, [1, 0]), (-1, [0, 1])], UNEQUAL),
        is(&[(2, [1, 0]), (1, [0, 1]), (-1, [0, 0])], UNEQUAL),
        is(&[(1, [1, 0]), (2, [0, 1]), (-1, [0, 0])], UNEQUAL),
    ]);
    let witness = solution(&system, 2);
    assert!(matches!(
        witness.coordinate(0),
        Some(Coordinate::Rational(_))
    ));
}

#[test]
fn the_shadow_of_a_polyhedron() {
    let _test = verin_test_support::start();
    // There is y with x < y and y <= 2 - x exactly for x < 1.
    let system = Formula::all(vec![
        is(&[(1, [1, 0]), (-1, [0, 1])], LESS),
        is(&[(1, [1, 0]), (1, [0, 1]), (-2, [0, 0])], AT_MOST),
    ]);
    let shadow = project_linear(&system, 2, &[1], &Limits::default(), &run())
        .unwrap()
        .unwrap();
    assert_eq!(done(shadow), is(&[(1, [1, 0]), (-1, [0, 0])], LESS));
    // x^2 is not linear.
    let other = is(&[(1, [2, 0])], GREATER);
    assert!(
        project_linear(&other, 2, &[1], &Limits::default(), &run())
            .unwrap()
            .is_none()
    );
}

#[test]
fn the_shadow_of_nothing() {
    let _test = verin_test_support::start();
    let shadow = project_linear(&Formula::False, 2, &[1], &Limits::default(), &run()).unwrap();
    assert_eq!(shadow, Some(Outcome::Done(Formula::False)));
}
