//! Quantifier elimination. Results are compared as conditions, by their truth
//! on a grid of parameters, and never by their form.

use verin_real_inequalities::{
    Coordinate, Formula, Limits, QuantifiedFormula, Quantifier, eliminate_quantifiers,
    solution_intervals,
};

use crate::support::*;

fn eliminate(count: usize, prefix: &[(Quantifier, usize)], formula: Formula) -> Formula {
    let problem = QuantifiedFormula {
        variable_count: count,
        prefix: prefix.to_vec(),
        formula,
    };
    done(eliminate_quantifiers(&problem, &Limits::default(), &run()).unwrap())
}

#[test]
#[ignore = "slow: a whole elimination"]
fn when_a_quadratic_equation_has_a_root() {
    let _test = verin_test_support::start();
    // x is variable 3; a, b, and c are 0, 1, and 2.
    let equation = is(
        &[(1, [1, 0, 0, 2]), (1, [0, 1, 0, 1]), (1, [0, 0, 1, 0])],
        EQUAL,
    );
    let result = eliminate(4, &[(Quantifier::Exists, 3)], equation);
    assert!(!result.mentions(3));
    for a in -2..=2i64 {
        for b in -2..=2i64 {
            for c in -2..=2i64 {
                let expected = if a == 0 {
                    b != 0 || c == 0
                } else {
                    b * b - 4 * a * c >= 0
                };
                let point = [a, b, c, 0].map(|value| rational(value, 1));
                assert_eq!(
                    result.holds_at(&point, &run()).unwrap(),
                    expected,
                    "{a} {b} {c}"
                );
            }
        }
    }
}

#[test]
#[ignore = "slow: a whole elimination"]
fn when_a_quartic_is_positive() {
    let _test = verin_test_support::start();
    // x^4 + a x + b > 0 for all x exactly when b > 0 and 256 b^3 > 27 a^4.
    let quartic = is(&[(1, [0, 0, 4]), (1, [1, 0, 1]), (1, [0, 1, 0])], GREATER);
    let result = eliminate(3, &[(Quantifier::ForAll, 2)], quartic);
    for a in -4..=4i64 {
        for b in -4..=4i64 {
            let point = [a, b, 0].map(|value| rational(value, 1));
            let expected = b > 0 && 256 * b.pow(3) > 27 * a.pow(4);
            assert_eq!(
                result.holds_at(&point, &run()).unwrap(),
                expected,
                "{a} {b}"
            );
        }
    }
}

#[test]
fn alternating_quantifiers() {
    let _test = verin_test_support::start();
    let (every, some) = (Quantifier::ForAll, Quantifier::Exists);
    // For all x there is y with y^3 = x, but not with y^2 = x.
    let cube = is(&[(1, [0, 3]), (-1, [1, 0])], EQUAL);
    assert_eq!(
        eliminate(2, &[(every, 0), (some, 1)], cube.clone()),
        Formula::True
    );
    let square = is(&[(1, [0, 2]), (-1, [1, 0])], EQUAL);
    assert_eq!(
        eliminate(2, &[(every, 0), (some, 1)], square),
        Formula::False
    );
    // No y works for all x.
    assert_eq!(eliminate(2, &[(some, 1), (every, 0)], cube), Formula::False);
}

#[test]
fn the_solutions_of_a_cubic_inequality() {
    let _test = verin_test_support::start();
    // x^3 - 3 x + 1 <= 0 up to the first root, and between the other two.
    let problem = QuantifiedFormula {
        variable_count: 1,
        prefix: Vec::new(),
        formula: is(&[(1, [3]), (-3, [1]), (1, [0])], AT_MOST),
    };
    let found = solution_intervals(&problem, 0, &Limits::default(), &run()).unwrap();
    let intervals = done(found);
    assert_eq!(intervals.len(), 2);
    assert!(intervals[0].lower.is_none());
    assert!(intervals[0].upper_is_included);
    assert!(intervals[1].lower_is_included && intervals[1].upper_is_included);
    // The last root is 2 cos(2 π / 9), about 1.532.
    let Some(Coordinate::Algebraic(last)) = &intervals[1].upper else {
        panic!("{intervals:?}");
    };
    assert!(last.lower() < &rational(1533, 1000));
    assert!(last.upper() > &rational(1532, 1000));
}

#[test]
fn a_single_solution_is_a_closed_interval() {
    let _test = verin_test_support::start();
    // There is y with (x - 1)^2 + y^2 <= 0 only for x = 1.
    let formula = is(
        &[(1, [2, 0]), (-2, [1, 0]), (1, [0, 2]), (1, [0, 0])],
        AT_MOST,
    );
    let problem = QuantifiedFormula {
        variable_count: 2,
        prefix: vec![(Quantifier::Exists, 1)],
        formula,
    };
    let found = solution_intervals(&problem, 0, &Limits::default(), &run()).unwrap();
    let intervals = done(found);
    let one = Some(Coordinate::Rational(rational(1, 1)));
    assert_eq!(intervals.len(), 1);
    assert_eq!((&intervals[0].lower, &intervals[0].upper), (&one, &one));
    assert!(intervals[0].lower_is_included && intervals[0].upper_is_included);
}

#[test]
#[ignore = "slow: a whole elimination"]
fn a_parameter_pair_at_which_the_polynomial_vanishes() {
    let _test = verin_test_support::start();
    // x z^3 = y has a solution z unless x = 0 and y != 0. At x = y = 0 the
    // polynomial is zero for every z.
    let equation = is(&[(1, [1, 0, 3]), (-1, [0, 1, 0])], EQUAL);
    let result = eliminate(3, &[(Quantifier::Exists, 2)], equation);
    for x in -2..=2i64 {
        for y in -2..=2i64 {
            let point = [x, y, 0].map(|value| rational(value, 1));
            assert_eq!(
                result.holds_at(&point, &run()).unwrap(),
                x != 0 || y == 0,
                "{x} {y}"
            );
        }
    }
}

#[test]
#[ignore = "slow: a whole elimination"]
fn strict_and_weak_bounds_at_the_border_of_a_region() {
    let _test = verin_test_support::start();
    // Some x has x^2 = a and x < b (or x <= b) exactly when a >= 0 and
    // -√a < b (or -√a <= b).
    for (signs, strict) in [(LESS, true), (AT_MOST, false)] {
        let square = is(&[(1, [0, 0, 2]), (-1, [1, 0, 0])], EQUAL);
        let bound = is(&[(1, [0, 0, 1]), (-1, [0, 1, 0])], signs);
        let formula = Formula::all(vec![square, bound]);
        let result = eliminate(3, &[(Quantifier::Exists, 2)], formula);
        for a in -1..=4i64 {
            for b in -2..=2i64 {
                let border = b <= 0 && b * b == a;
                let inside = a >= 0 && (b > 0 || b * b < a);
                let point = [a, b, 0].map(|value| rational(value, 1));
                assert_eq!(
                    result.holds_at(&point, &run()).unwrap(),
                    inside || (border && !strict),
                    "{a} {b}"
                );
            }
        }
    }
}

#[test]
#[ignore = "slow: a whole elimination"]
fn roots_that_only_derivatives_tell_apart() {
    let _test = verin_test_support::start();
    // x is a root of t^3 - 7 t + 6 - y^4, but not the largest. For y = 0 the
    // roots are -3, 1, and 2, and the same factors vanish at all of them.
    let root = is(
        &[
            (1, [3, 0, 0]),
            (-7, [1, 0, 0]),
            (-1, [0, 4, 0]),
            (6, [0, 0, 0]),
        ],
        EQUAL,
    );
    let other = is(
        &[
            (1, [0, 0, 3]),
            (-7, [0, 0, 1]),
            (-1, [0, 4, 0]),
            (6, [0, 0, 0]),
        ],
        EQUAL,
    );
    let above = is(&[(1, [0, 0, 1]), (-1, [1, 0, 0])], GREATER);
    let formula = Formula::all(vec![root, other, above]);
    let result = eliminate(3, &[(Quantifier::Exists, 2)], formula);
    for x in -3..=3i64 {
        for y in -1..=1i64 {
            let point = [x, y, 0].map(|value| rational(value, 1));
            assert_eq!(
                result.holds_at(&point, &run()).unwrap(),
                y == 0 && (x == -3 || x == 1),
                "{x} {y}"
            );
        }
    }
}

#[test]
fn when_a_monic_quadratic_has_a_root() {
    let _test = verin_test_support::start();
    // Some x has x^2 + a x + 1 = 0 exactly when a^2 >= 4, and then it is
    // positive only for a < 0.
    let equation = is(&[(1, [0, 2]), (1, [1, 1]), (1, [0, 0])], EQUAL);
    let result = eliminate(2, &[(Quantifier::Exists, 1)], equation);
    for a in -3..=3i64 {
        let point = [rational(a, 1), rational(0, 1)];
        assert_eq!(result.holds_at(&point, &run()).unwrap(), a * a >= 4, "{a}");
    }
}

#[test]
fn a_strict_and_a_weak_bound_for_a_linear_coefficient() {
    let _test = verin_test_support::start();
    // Some x >= 0 has a x < 0 (or a x + 1 <= 0) exactly when a < 0.
    let positive = is(&[(1, [0, 1])], AT_LEAST);
    for (constant, signs) in [(0, LESS), (1, AT_MOST)] {
        let product = is(&[(1, [1, 1]), (constant, [0, 0])], signs);
        let formula = Formula::all(vec![positive.clone(), product]);
        let result = eliminate(2, &[(Quantifier::Exists, 1)], formula);
        for a in -1..=1i64 {
            let point = [rational(a, 1), rational(0, 1)];
            assert_eq!(result.holds_at(&point, &run()).unwrap(), a < 0, "{a}");
        }
    }
}
