//! Whether conditions have solutions, and whether they always hold.

use verin_real_inequalities::{Coordinate, Formula, Limits, Outcome, SignSet, sometimes};

use crate::support::*;

#[test]
#[ignore = "slow: a whole search"]
fn the_open_disc_stays_below_its_tangent_hyperbola() {
    let _test = verin_test_support::start();
    // x^2 + y^2 < 1 gives 2 x y < 1, since (x - y)^2 >= 0.
    let disc = is(&[(1, [2, 0]), (1, [0, 2]), (-1, [0, 0])], LESS);
    let above = is(&[(2, [1, 1]), (-1, [0, 0])], GREATER);
    refutation(&Formula::all(vec![disc, above]), 2);
}

#[test]
#[ignore = "slow: a whole search"]
fn the_closed_disc_touches_its_tangent_hyperbola() {
    let _test = verin_test_support::start();
    // Only ±(1/√2, 1/√2) satisfy both.
    let disc = is(&[(1, [2, 0]), (1, [0, 2]), (-1, [0, 0])], AT_MOST);
    let above = is(&[(2, [1, 1]), (-1, [0, 0])], AT_LEAST);
    let witness = solution(&Formula::all(vec![disc, above]), 2);
    for variable in 0..2 {
        assert!(matches!(
            witness.coordinate(variable),
            Some(Coordinate::Algebraic(_))
        ));
    }
}

#[test]
#[ignore = "slow: a whole search"]
fn a_cubic_has_no_root_beyond_its_largest() {
    let _test = verin_test_support::start();
    // The roots of x^3 - 3 x + 1 are about -1.879, 0.347, and 1.532.
    let root = is(&[(1, [3]), (-3, [1]), (1, [0])], EQUAL);
    let beyond = |bound: i64| is(&[(1, [1]), (-bound, [0])], GREATER);
    solution(&Formula::all(vec![root.clone(), beyond(1)]), 1);
    refutation(&Formula::all(vec![root, beyond(2)]), 1);
}

#[test]
#[ignore = "slow: a whole search"]
fn quadratic_forms_are_told_apart() {
    let _test = verin_test_support::start();
    let form = |middle: i64| is(&[(1, [2, 0]), (middle, [1, 1]), (1, [0, 2])], AT_LEAST);
    // x^2 + m x y + y^2 is never negative exactly for |m| <= 2.
    for middle in -2..=2 {
        assert!(holds_always(&form(middle), 2));
    }
    for middle in [-3, 3] {
        assert!(!holds_always(&form(middle), 2));
    }
}

#[test]
#[ignore = "slow: a whole search"]
fn motzkins_polynomial_is_nonnegative_but_not_positive() {
    let _test = verin_test_support::start();
    // Nonnegative by the inequality of the means, zero at (±1, ±1), and no
    // sum of squares.
    let terms = [(1, [4, 2]), (1, [2, 4]), (-3, [2, 2]), (1, [0, 0])];
    assert!(holds_always(&is(&terms, AT_LEAST), 2));
    assert!(!holds_always(&is(&terms, GREATER), 2));
}

#[test]
#[ignore = "slow: a whole search"]
fn a_polynomial_that_vanishes_on_a_line_is_treated() {
    let _test = verin_test_support::start();
    // x^2 = y^2 z with z < 0 leaves only x = y = 0.
    let surface = is(&[(1, [2, 0, 0]), (-1, [0, 2, 1])], EQUAL);
    let below = is(&[(1, [0, 0, 1])], LESS);
    let base = Formula::all(vec![surface, below]);
    solution(&base, 3);
    let off = is(&[(1, [0, 1, 0])], UNEQUAL);
    let found = sometimes(
        &Formula::all(vec![base, off]),
        3,
        &Limits::default(),
        &run(),
    );
    assert!(matches!(
        done(found.unwrap()),
        verin_real_inequalities::Existence::Impossible(_)
    ));
}

#[test]
#[ignore = "slow: a whole search"]
fn independent_parts_and_equations_are_used() {
    let _test = verin_test_support::start();
    // z = x + 1, x^2 = 2, x < 0, and w^3 = 5: two parts and a solved variable.
    let parts = vec![
        is(
            &[(1, [0, 0, 1, 0]), (-1, [1, 0, 0, 0]), (-1, [0, 0, 0, 0])],
            EQUAL,
        ),
        is(&[(1, [2, 0, 0, 0]), (-2, [0, 0, 0, 0])], EQUAL),
        is(&[(1, [1, 0, 0, 0])], LESS),
        is(&[(1, [0, 0, 0, 3]), (-5, [0, 0, 0, 0])], EQUAL),
    ];
    let witness = solution(&Formula::all(parts.clone()), 4);
    // z = 1 - √2 is negative.
    let Some(z) = witness.coordinate(2) else {
        panic!("no value for z");
    };
    assert!(z.bounds().0.signum() < 0);
    let mut contradicting = parts;
    contradicting.push(is(&[(1, [0, 0, 1, 0])], GREATER));
    refutation(&Formula::all(contradicting), 4);
}

#[test]
fn a_limit_gives_no_answer() {
    let _test = verin_test_support::start();
    let limits = Limits {
        covering_intervals: 1,
        substitution_atoms: 1,
        cells: 1,
        ..Limits::default()
    };
    let disc = is(&[(1, [2, 0]), (1, [0, 2]), (-1, [0, 0])], LESS);
    let above = is(&[(2, [1, 1]), (-1, [0, 0])], GREATER);
    let found = sometimes(&Formula::all(vec![disc, above]), 2, &limits, &run()).unwrap();
    assert!(matches!(found, Outcome::Undecided(_)));
}

#[test]
fn polynomials_of_another_ring_are_an_error() {
    let _test = verin_test_support::start();
    let formula = is(&[(1, [1, 0])], LESS);
    assert!(sometimes(&formula, 3, &Limits::default(), &run()).is_err());
}

#[test]
#[ignore = "slow: a whole search"]
fn a_root_over_a_root_over_a_root() {
    let _test = verin_test_support::start();
    // x = 2^(1/3), then y^3 = x^2, then z^3 = x^2 y. No equation is linear in
    // a variable with a constant factor, so none is used up.
    let parts = vec![
        is(&[(1, [3, 0, 0]), (-2, [0, 0, 0])], EQUAL),
        is(&[(1, [0, 3, 0]), (-1, [2, 0, 0])], EQUAL),
        is(&[(1, [0, 0, 3]), (-1, [2, 1, 0])], EQUAL),
    ];
    solution(&Formula::all(parts.clone()), 3);
    // z > y, because y > 1 gives z^3 = y^3 y > y^3.
    let mut wrong = parts;
    wrong.push(is(&[(1, [0, 0, 1]), (-1, [0, 1, 0])], AT_MOST));
    refutation(&Formula::all(wrong), 3);
}

#[test]
#[ignore = "slow: a whole search"]
fn a_double_root_over_an_irrational_value() {
    let _test = verin_test_support::start();
    // For x = √2 the polynomial y^2 - 2 x y + 2 is (y - √2)^2.
    let parts = vec![
        is(&[(1, [2, 0]), (-2, [0, 0])], EQUAL),
        is(&[(1, [1, 0])], GREATER),
        is(&[(1, [0, 2]), (-2, [1, 1]), (2, [0, 0])], AT_MOST),
    ];
    solution(&Formula::all(parts.clone()), 2);
    let mut wrong = parts;
    wrong.push(is(&[(1, [0, 1]), (-1, [1, 0])], UNEQUAL));
    refutation(&Formula::all(wrong), 2);
}

/// The open or closed unit disc where x >= 1.
fn disc_right_of_one(signs: SignSet) -> Formula {
    Formula::all(vec![
        is(&[(1, [2, 0]), (1, [0, 2]), (-1, [0, 0])], signs),
        is(&[(1, [1, 0]), (-1, [0, 0])], AT_LEAST),
    ])
}

#[test]
fn a_closed_disc_meets_its_tangent() {
    let _test = verin_test_support::start();
    let witness = solution(&disc_right_of_one(AT_MOST), 2);
    for (variable, value) in [(0, 1), (1, 0)] {
        let expected = Coordinate::Rational(rational(value, 1));
        assert_eq!(witness.coordinate(variable), Some(&expected));
    }
}

#[test]
#[ignore = "slow: a whole search"]
fn an_open_disc_misses_its_tangent() {
    let _test = verin_test_support::start();
    refutation(&disc_right_of_one(LESS), 2);
}

#[test]
fn an_irrational_solution() {
    let _test = verin_test_support::start();
    let root = is(&[(1, [2]), (-2, [0])], EQUAL);
    let witness = solution(&root, 1);
    assert!(matches!(
        witness.coordinate(0),
        Some(Coordinate::Algebraic(_))
    ));
}
