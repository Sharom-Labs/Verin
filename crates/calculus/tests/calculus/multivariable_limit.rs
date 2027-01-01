//! Limits of quotients of polynomials in several variables.

use verin_calculus::multivariable_limit::{Answer, Proof, multivariable_limit, verify};

use crate::engine::*;
use crate::support::{declare, parse, with_ctx};

const SYMBOLS: [&str; 3] = ["x", "y", "z"];

/// The limit at 0 in the first `count` of `x`, `y`, `z`, which its own
/// checker accepts.
fn at_zero(ctx: &Ctx<'_>, input: &str, count: usize) -> Answer {
    declare(ctx, &SYMBOLS.map(|name| (name, "Reals")));
    let point: Vec<(Expr, Rational)> = SYMBOLS[..count]
        .iter()
        .map(|name| (parse(ctx, name), Rational::ZERO))
        .collect();
    let e = parse(ctx, input);
    let answer = multivariable_limit(ctx, e, &point).unwrap();
    assert!(verify(ctx, e, &point, &answer).unwrap(), "{input}");
    answer
}

fn proved_by_a_bound(rows: &[(&str, usize, &str)]) {
    with_ctx(|ctx| {
        for &(input, count, expected) in rows {
            let Answer::Limit { value, proof } = at_zero(ctx, input, count) else {
                panic!("{input} has a limit");
            };
            assert_eq!(value, parse(ctx, expected), "{input}");
            assert!(matches!(proof, Proof::Squeeze(_)), "{input}");
        }
        Ok(())
    });
}

#[test]
fn limits_proved_by_a_bound() {
    proved_by_a_bound(&[
        ("x^2*y/(x^2 + y^2)", 2, "0"),
        ("(x^2 + y^2 + x^3)/(x^2 + y^2)", 2, "1"),
    ]);
}

#[test]
fn infinite_limits_proved_by_a_bound() {
    proved_by_a_bound(&[
        ("1/(x^2 + y^2)", 2, "infinity"),
        ("(x - 1)/(x^4 + y^2)", 2, "-infinity"),
    ]);
}

/// With different weights, and with a mixed term that is dominated only
/// after rescaling.
#[test]
fn limits_proved_by_a_scaled_bound() {
    proved_by_a_bound(&[
        ("x^2*y^2/(x^2 + y^4)", 2, "0"),
        ("x^3/(x^2 - 3*x*y + 9*y^2)", 2, "0"),
    ]);
}

#[test]
fn a_limit_in_three_variables_proved_by_a_bound() {
    proved_by_a_bound(&[("x*y*z/(x^2 + y^2 + z^2)", 3, "0")]);
}

fn has_two_limits(rows: &[(&str, usize)]) {
    with_ctx(|ctx| {
        for &(input, count) in rows {
            let answer = at_zero(ctx, input, count);
            let Answer::NoLimit { paths } = answer else {
                panic!("{input} has no limit: {answer:?}");
            };
            assert_ne!(paths[0].limit, paths[1].limit, "{input}");
        }
        Ok(())
    });
}

#[test]
fn two_paths_with_different_limits() {
    has_two_limits(&[("x*y/(x^2 + y^2)", 2), ("1/(x*y)", 2)]);
}

#[test]
fn two_paths_past_a_double_line() {
    has_two_limits(&[("x^2*y^2/(x^2*y^2 + (x - y)^2)", 2)]);
}

#[test]
fn two_paths_in_three_variables() {
    has_two_limits(&[("(x*y + y*z)/(x^2 + y^2 + z^2)", 3)]);
}

#[test]
#[ignore = "slow: many paths before the two"]
fn two_paths_found_late() {
    has_two_limits(&[
        // Every line gives 0, the parabola y = x² gives 1/2.
        ("x^2*y/(x^4 + y^2)", 2),
        // The denominator vanishes on a line through the point.
        ("x*y/(x + y)", 2),
    ]);
}

fn is_incomplete(input: &str) {
    with_ctx(|ctx| {
        let answer = at_zero(ctx, input, 2);
        assert!(matches!(answer, Answer::Incomplete { .. }), "{input}");
        Ok(())
    });
}

#[test]
fn what_is_no_quotient_of_rational_polynomials_is_incomplete() {
    is_incomplete("sin(x*y)/(x^2 + y^2)");
    is_incomplete("a*x^3/(x^2 + y^2)");
}

/// `x⁴y⁴/(x²y² + (x² + y²)³) ≤ x²y² → 0`, but the lowest part of the
/// denominator is not positive definite.
#[test]
#[ignore = "slow: tries every path"]
fn what_is_not_proved_is_incomplete() {
    is_incomplete("x^4*y^4/(x^2*y^2 + (x^2 + y^2)^3)");
}

fn at_another_point(input: &str, expected: &str, verified: bool) {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("y", "Reals")]);
        let whole = |n| Rational::from_integer(Integer::from_i64(n));
        let point = [(parse(ctx, "x"), whole(1)), (parse(ctx, "y"), whole(-2))];
        let e = parse(ctx, input);
        let answer = multivariable_limit(ctx, e, &point)?;
        let Answer::Limit { value, .. } = &answer else {
            panic!("{answer:?}");
        };
        assert_eq!(*value, parse(ctx, expected));
        assert!(!verified || verify(ctx, e, &point, &answer)?);
        Ok(())
    });
}

#[test]
fn a_point_that_is_not_the_origin() {
    at_another_point("(x - 1)^3/((x - 1)^2 + (y + 2)^2) + y", "-2", false);
}

#[test]
fn a_limit_at_a_point_that_is_not_the_origin_is_verified() {
    at_another_point("(x - 1)^3/((x - 1)^2 + (y + 2)^2)", "0", true);
}

#[test]
#[ignore = "slow: a product of the variables beside the quotient, and its check"]
fn a_limit_with_a_product_at_a_point_that_is_not_the_origin() {
    at_another_point("(x - 1)^3/((x - 1)^2 + (y + 2)^2) + x*y", "-2", true);
}

#[test]
fn a_changed_answer_is_not_verified() {
    with_ctx(|ctx| {
        declare(ctx, &SYMBOLS.map(|name| (name, "Reals")));
        let point = [
            (parse(ctx, "x"), Rational::ZERO),
            (parse(ctx, "y"), Rational::ZERO),
        ];
        let e = parse(ctx, "x^2*y/(x^2 + y^2)");
        let Answer::Limit { proof, .. } = multivariable_limit(ctx, e, &point)? else {
            panic!("the limit is 0");
        };
        let wrong = Answer::Limit {
            value: parse(ctx, "1"),
            proof,
        };
        assert!(!verify(ctx, e, &point, &wrong)?);
        Ok(())
    });
}

fn in_domain(domain: &str, input: &str, accepted: fn(&Answer) -> bool) {
    with_ctx(|ctx| {
        declare(ctx, &[("x", domain), ("y", domain)]);
        let point = [
            (parse(ctx, "x"), Rational::ZERO),
            (parse(ctx, "y"), Rational::ZERO),
        ];
        let answer = multivariable_limit(ctx, parse(ctx, input), &point)?;
        assert!(accepted(&answer), "{input}: {answer:?}");
        Ok(())
    });
}

/// `x·y/(x + y) ≤ min(x, y)` for positive `x`, `y`; the path that shows
/// another limit for real ones leaves the domain.
#[test]
fn the_domain_of_the_variables_counts() {
    let incomplete = |answer: &Answer| matches!(answer, Answer::Incomplete { .. });
    in_domain("PositiveReals", "x*y/(x + y)", incomplete);
    in_domain("Integers", "x*y/(x^2 + y^2)", incomplete);
}

/// The denominator vanishes on a path to 0 that real variables don't have.
#[test]
fn a_bound_for_real_variables_is_none_for_complex_ones() {
    in_domain("Complexes", "1/(x^2 + y)", |answer| {
        !matches!(answer, Answer::Limit { .. })
    });
}

/// Complex `x`, `y` make `x² + y²` zero near 0.
#[test]
#[ignore = "slow: tries every path"]
fn a_sum_of_complex_squares_has_zeros() {
    in_domain("Complexes", "1/(x^2 + y^2)", |answer| {
        !matches!(answer, Answer::Limit { .. })
    });
}

/// A limit where the variable has no values near the point says nothing.
#[test]
fn a_point_that_the_variables_do_not_approach() {
    for domain in ["PositiveReals", "Integers"] {
        with_ctx(|ctx| {
            declare(ctx, &[("x", domain), ("y", "Reals")]);
            let point = [
                (
                    parse(ctx, "x"),
                    Rational::from_integer(Integer::from_i64(-1)),
                ),
                (parse(ctx, "y"), Rational::ZERO),
            ];
            let answer = multivariable_limit(ctx, parse(ctx, "x + y"), &point)?;
            assert!(matches!(answer, Answer::Incomplete { .. }), "{domain}");
            Ok(())
        });
    }
}
