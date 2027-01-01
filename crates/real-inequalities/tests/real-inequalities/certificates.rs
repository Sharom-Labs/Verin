//! Certificates are refused for questions they don't belong to.

use verin_real_inequalities::{Formula, Limits, Reason, Verification};

use crate::support::*;

fn disc_and(product_above: i64) -> Formula {
    Formula::all(vec![
        is(&[(1, [2, 0]), (1, [0, 2]), (-1, [0, 0])], LESS),
        is(&[(2, [1, 1]), (-product_above, [0, 0])], GREATER),
    ])
}

#[test]
fn a_covering_does_not_fit_a_satisfiable_formula() {
    let _test = verin_test_support::start();
    let found = refutation(&disc_and(1), 2);
    assert!(matches!(found.reason(), Reason::Covering { .. }));
    // 2 x y > 0 has solutions in the disc, so no record can pass.
    let checked = found
        .check(&disc_and(0), 2, &Limits::default(), &run())
        .unwrap();
    assert_eq!(done(checked), Verification::Invalid);
}

#[test]
fn multipliers_do_not_fit_another_system() {
    let _test = verin_test_support::start();
    let system = |bound: i64| {
        Formula::all(vec![
            is(&[(1, [1, 0]), (1, [0, 1]), (-bound, [0, 0])], GREATER),
            is(&[(1, [1, 0]), (-1, [0, 0])], AT_MOST),
            is(&[(1, [0, 1]), (-1, [0, 0])], AT_MOST),
        ])
    };
    let found = refutation(&system(2), 2);
    let checked = found
        .check(&system(1), 2, &Limits::default(), &run())
        .unwrap();
    assert_eq!(done(checked), Verification::Invalid);
}

#[test]
fn a_point_is_no_solution_of_another_formula() {
    let _test = verin_test_support::start();
    let root = |constant: i64| {
        Formula::all(vec![
            is(&[(1, [2]), (-constant, [0])], EQUAL),
            is(&[(1, [1])], GREATER),
        ])
    };
    let witness = solution(&root(2), 1);
    let checked = witness.check(&root(3), &Limits::default(), &run()).unwrap();
    assert!(!done(checked));
}
