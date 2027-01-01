//! Answers compared with a second way to decide them, on conditions chosen by
//! hand and at random. `line` decides on a line over rational values, at the
//! boundary points as well as between them.

use verin_arithmetic::Rational;
use verin_real_inequalities::{
    Existence, Formula, Limit, Limits, Outcome, QuantifiedFormula, Quantifier, Verification,
    eliminate_quantifiers, sometimes,
};

use crate::line::{holds, line};
use crate::random::{self, Random};
use crate::support::*;

/// Every method, and the ones left when the first is, or the first two are,
/// taken away.
fn methods() -> [Limits; 3] {
    [
        Limits::default(),
        Limits {
            covering_intervals: 0,
            ..Limits::default()
        },
        Limits {
            covering_intervals: 0,
            substitution_atoms: 0,
            ..Limits::default()
        },
    ]
}

/// All points with these coordinates; the last one is zero.
fn grid(values: &[(i64, i64)], count: usize) -> Vec<Vec<Rational>> {
    let mut points = vec![Vec::new()];
    for _ in 1..count {
        points = points
            .into_iter()
            .flat_map(|point: Vec<Rational>| {
                values.iter().map(move |&(numerator, denominator)| {
                    let mut next = point.clone();
                    next.push(rational(numerator, denominator));
                    next
                })
            })
            .collect();
    }
    for point in &mut points {
        point.push(Rational::ZERO);
    }
    points
}

/// Removes the quantifier of the last variable and compares the result with
/// the truth on the lines over `points`. How many of the methods answered.
fn compare_elimination(
    formula: &Formula,
    count: usize,
    quantifier: Quantifier,
    points: &[Vec<Rational>],
) -> usize {
    let problem = QuantifiedFormula {
        variable_count: count,
        prefix: vec![(quantifier, count - 1)],
        formula: formula.clone(),
    };
    let mut answers = 0;
    for limits in [&methods()[0], &methods()[2]] {
        let Outcome::Done(result) = eliminate_quantifiers(&problem, limits, &run()).unwrap() else {
            continue;
        };
        answers += 1;
        assert!(!result.mentions(count - 1));
        for point in points {
            let truth = line(formula, count - 1, point);
            let expected = match quantifier {
                Quantifier::Exists => truth.contains(&true),
                Quantifier::ForAll => !truth.contains(&false),
            };
            assert_eq!(
                holds(&result, point),
                expected,
                "{quantifier:?} {formula:?} at {point:?} gave {result:?}"
            );
        }
    }
    answers
}

/// Whether solutions exist, by every method. A refutation is compared with the
/// lines over `points`.
fn compare_existence(formula: &Formula, count: usize, points: &[Vec<Rational>]) -> Option<bool> {
    let mut answer = None;
    for limits in methods() {
        let Outcome::Done(found) = sometimes(formula, count, &limits, &run()).unwrap() else {
            continue;
        };
        let possible = match found {
            Existence::Possible(witness) => {
                let checked = witness.check(formula, &limits, &run()).unwrap();
                assert_eq!(checked, Outcome::Done(true));
                true
            }
            Existence::Impossible(refutation) => {
                let checked = refutation.check(formula, count, &limits, &run()).unwrap();
                assert_ne!(checked, Outcome::Done(Verification::Invalid));
                for point in points {
                    assert!(
                        !line(formula, count - 1, point).contains(&true),
                        "{formula:?} holds over {point:?}"
                    );
                }
                false
            }
        };
        assert_eq!(*answer.get_or_insert(possible), possible, "{formula:?}");
    }
    answer
}

const SMALL: [(i64, i64); 3] = [(-1, 1), (0, 1), (1, 1)];
const LARGE: [(i64, i64); 9] = [
    (-2, 1),
    (-1, 1),
    (-3, 4),
    (0, 1),
    (1, 3),
    (1, 2),
    (1, 1),
    (3, 2),
    (2, 1),
];

#[test]
#[ignore = "slow: several searches"]
fn a_root_on_the_border_of_weak_bounds() {
    let _test = verin_test_support::start();
    // z^2 >= x, z^2 + z <= x + y, and z > 0: at x = y = 1 both bounds are 1,
    // and each is the value of a square root.
    let formula = Formula::all(vec![
        is(&[(1, [0, 0, 2]), (-1, [1, 0, 0])], AT_LEAST),
        is(
            &[
                (1, [0, 0, 2]),
                (1, [0, 0, 1]),
                (-1, [1, 0, 0]),
                (-1, [0, 1, 0]),
            ],
            AT_MOST,
        ),
        is(&[(1, [0, 0, 1])], GREATER),
    ]);
    let points = [[1, 1], [1, 0], [0, 1]].map(|[x, y]| [x, y, 0].map(|v| rational(v, 1)).to_vec());
    assert_eq!(
        compare_elimination(&formula, 3, Quantifier::Exists, &points),
        2
    );
}

#[test]
#[ignore = "slow: several searches"]
fn signs_at_a_point_over_a_negative_leading_coefficient() {
    let _test = verin_test_support::start();
    // x = √2 and (x - 2) y^2 + 1 = 0, so y^2 = 1 + √2/2 = 1.7071...
    let point = solution(
        &Formula::all(vec![
            is(&[(1, [2, 0]), (-2, [0, 0])], EQUAL),
            is(&[(1, [1, 0])], GREATER),
            is(&[(1, [1, 2]), (-2, [0, 2]), (1, [0, 0])], EQUAL),
            is(&[(1, [0, 1])], GREATER),
        ]),
        2,
    );
    for (bound, signs) in [(17_071, GREATER), (17_072, LESS)] {
        let condition = is(&[(10_000, [0, 2]), (-bound, [0, 0])], signs);
        let holds =
            |formula: &Formula| done(point.check(formula, &Limits::default(), &run()).unwrap());
        assert!(holds(&condition));
        assert!(!holds(&condition.negate()));
    }
}

#[test]
#[ignore = "slow: root isolation over two algebraic coordinates"]
fn roots_over_a_negative_leading_coefficient() {
    let _test = verin_test_support::start();
    // x = √2 and y = √1.7071... as above. Then z^3 - 3 z = y has three
    // roots, -1.4..., -0.4..., and 1.9..., since |y| < 2. The quantifiers fix
    // the order of the variables.
    for (from, to, expected) in [
        (-2, -1, true),
        (-1, 0, true),
        (0, 1, false),
        (1, 2, true),
        (2, 3, false),
    ] {
        let root = Formula::all(vec![
            is(&[(1, [0, 0, 3]), (-3, [0, 0, 1]), (-1, [0, 1, 0])], EQUAL),
            is(&[(1, [0, 0, 1]), (-from, [0, 0, 0])], GREATER),
            is(&[(1, [0, 0, 1]), (-to, [0, 0, 0])], LESS),
        ]);
        let other = is(&[(1, [1, 2, 0]), (-2, [0, 2, 0]), (1, [0, 0, 0])], UNEQUAL);
        let negative = is(&[(1, [0, 1, 0])], LESS);
        let problem = QuantifiedFormula {
            variable_count: 3,
            prefix: vec![
                (Quantifier::Exists, 0),
                (Quantifier::ForAll, 1),
                (Quantifier::Exists, 2),
            ],
            formula: Formula::all(vec![
                is(&[(1, [2, 0, 0]), (-2, [0, 0, 0])], EQUAL),
                is(&[(1, [1, 0, 0])], GREATER),
                Formula::any(vec![other, negative, root]),
            ]),
        };
        let found = eliminate_quantifiers(&problem, &Limits::default(), &run()).unwrap();
        assert_eq!(done(found), Formula::from_bool(expected), "{from} {to}");
    }
}

#[test]
#[ignore = "slow: several searches"]
fn a_value_near_zero_is_not_zero() {
    let _test = verin_test_support::start();
    let point = solution(
        &Formula::all(vec![
            is(&[(1, [2]), (-2, [0])], EQUAL),
            is(&[(1, [1])], GREATER),
        ]),
        1,
    );
    // p^2 = 2 q^2 - 1, so q √2 - p is positive and below 2^-60.
    let (p, q) = (2_850_877_693_509_864_481, 2_015_874_949_414_289_041);
    for (signs, expected) in [(GREATER, true), (EQUAL, false), (LESS, false)] {
        let condition = is(&[(q, [1]), (-p, [0])], signs);
        let checked = point.check(&condition, &Limits::default(), &run()).unwrap();
        assert_eq!(done(checked), expected);
    }
}

#[test]
#[ignore = "slow: several searches"]
fn a_line_on_which_the_discriminant_vanishes_is_cut_where_roots_cross() {
    let _test = verin_test_support::start();
    // f = w^2 (w - z + 1) + x w + y. Over x = y = 0 two of the three roots in
    // w are equal for every z, so the discriminant is zero on that whole line,
    // and the third root crosses them at z = 1. Some w < 0 has f > 0 exactly
    // for z < 1. Only what is left of the discriminant after the powers of x
    // and y are divided out shows the place.
    let f = is(
        &[
            (1, [0, 0, 0, 3]),
            (-1, [0, 0, 1, 2]),
            (1, [0, 0, 0, 2]),
            (1, [1, 0, 0, 1]),
            (1, [0, 1, 0, 0]),
        ],
        GREATER,
    );
    let problem = QuantifiedFormula {
        variable_count: 4,
        prefix: vec![(Quantifier::ForAll, 2), (Quantifier::Exists, 3)],
        formula: Formula::all(vec![f, is(&[(1, [0, 0, 0, 1])], LESS)]),
    };
    let result = done(eliminate_quantifiers(&problem, &Limits::default(), &run()).unwrap());
    assert!(!holds(&result, &[0; 4].map(|value| rational(value, 1))));
}

#[test]
#[ignore = "slow: several searches"]
fn limits_take_answers_away_and_never_change_them() {
    let _test = verin_test_support::start();
    // The open disc and the hyperbola that it touches.
    let formula = Formula::all(vec![
        is(&[(1, [2, 0]), (1, [0, 2]), (-1, [0, 0])], LESS),
        is(&[(2, [1, 1]), (-1, [0, 0])], GREATER),
    ]);
    for polynomial_work in [0, 1_000, 100_000] {
        let limits = Limits {
            polynomial_work,
            ..Limits::default()
        };
        let found = sometimes(&formula, 2, &limits, &run()).unwrap();
        assert!(!matches!(found, Outcome::Done(Existence::Possible(_))));
    }
}

#[test]
fn a_huge_degree_is_declined_before_it_is_written_out() {
    let _test = verin_test_support::start();
    let formula = is(&[(1, [4_000_000_001]), (-3, [1]), (1, [0])], GREATER);
    for limits in methods() {
        let found = sometimes(&formula, 1, &limits, &run()).unwrap();
        assert!(matches!(found, Outcome::Undecided(_)));
    }
}

#[test]
#[ignore = "slow: 3,000 random conditions in one variable"]
fn random_conditions_on_a_line() {
    let _test = verin_test_support::start();
    for seed in 0..3_000 {
        let formula = random::formula(&mut Random::new(seed), 1, 4);
        let expected = line(&formula, 0, &[Rational::ZERO]).contains(&true);
        assert_eq!(compare_existence(&formula, 1, &[]), Some(expected));
    }
}

#[test]
#[ignore = "slow: 500 random conditions in the plane"]
fn random_conditions_in_the_plane() {
    let _test = verin_test_support::start();
    let points = grid(&LARGE, 2);
    for seed in 0..500 {
        let formula = random::formula(&mut Random::new(seed), 2, 4);
        assert!(compare_existence(&formula, 2, &points).is_some());
        for quantifier in [Quantifier::Exists, Quantifier::ForAll] {
            assert_eq!(compare_elimination(&formula, 2, quantifier, &points), 2);
        }
    }
    // A covering whose neighboring roots must not cross.
    let formula = random::formula(&mut Random::new(1_292), 2, 4);
    compare_existence(&formula, 2, &points);
}

#[test]
#[ignore = "slow: 60 random conditions in space"]
fn random_conditions_in_space() {
    let _test = verin_test_support::start();
    let points = grid(&LARGE, 3);
    // The last two tell a root of a constant leading coefficient.
    for seed in (0..60).chain([130, 134]) {
        let formula = random::formula(&mut Random::new(seed), 3, 3);
        assert!(compare_existence(&formula, 3, &points).is_some());
        for quantifier in [Quantifier::Exists, Quantifier::ForAll] {
            assert!(compare_elimination(&formula, 3, quantifier, &points) > 0);
        }
    }
}

#[test]
#[ignore = "slow: 200 random conditions whose polynomials vanish on a line"]
fn random_conditions_that_vanish_on_a_line() {
    let _test = verin_test_support::start();
    let points = grid(&SMALL, 3);
    let mut answers = 0;
    for seed in 0..200 {
        let formula = random::vanishing(&mut Random::new(seed), 3);
        answers += usize::from(compare_existence(&formula, 3, &points).is_some());
    }
    assert!(answers > 190, "{answers}");
}

#[test]
fn a_few_random_conditions() {
    let _test = verin_test_support::start();
    for seed in 0..2 {
        let formula = random::formula(&mut Random::new(seed), 1, 2);
        let expected = line(&formula, 0, &[Rational::ZERO]).contains(&true);
        assert_eq!(compare_existence(&formula, 1, &[]), Some(expected));
    }
}

#[test]
fn too_little_work_gives_no_answer() {
    let _test = verin_test_support::start();
    let formula = is(&[(1, [5]), (-3, [1]), (1, [0])], EQUAL);
    for polynomial_work in [0, 1_000] {
        let limits = Limits {
            polynomial_work,
            ..Limits::default()
        };
        let found = sometimes(&formula, 1, &limits, &run()).unwrap();
        assert_eq!(found, Outcome::Undecided(Limit::PolynomialWork));
    }
}
