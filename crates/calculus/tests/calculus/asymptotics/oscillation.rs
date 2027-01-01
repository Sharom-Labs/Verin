//! Limits superior and inferior, and nonexistence by two sequences.

use verin_calculus::asymptotics::oscillation::{
    LimitPoints, LimitPointsAnswer, limit_points, verify,
};
use verin_calculus::asymptotics::{Approach, oscillation};

use super::equal;
use crate::engine::*;
use crate::limit::{limit_declared, real_limit};
use crate::support::{declare, parse, with_ctx};

fn found(ctx: &Ctx<'_>, input: &str) -> Option<LimitPoints> {
    declare(ctx, &[("x", "Reals")]);
    let (e, x) = (parse(ctx, input), parse(ctx, "x"));
    match limit_points(ctx, e, x, Approach::Infinity).unwrap() {
        LimitPointsAnswer::Found(points) => Some(*points),
        LimitPointsAnswer::Undecided { .. } => None,
    }
}

fn attains(rows: &[(&str, &str, &str)]) {
    with_ctx(|ctx| {
        for &(input, low, high) in rows {
            let points = found(ctx, input).unwrap();
            assert!(equal(ctx, points.inferior, parse(ctx, low)), "{input}");
            assert!(equal(ctx, points.superior, parse(ctx, high)), "{input}");
            assert!(points.witness.is_some(), "{input}");
            assert!(verify(ctx, &points)?, "{input}");
        }
        Ok(())
    });
}

#[test]
fn bounds_that_are_attained() {
    attains(&[
        ("sin(x)", "-1", "1"),
        ("sin(x) + cos(x)", "-sqrt(2)", "sqrt(2)"),
        ("sin(x)^2", "0", "1"),
    ]);
}

#[test]
fn bounds_of_products_and_sums_are_attained() {
    attains(&[
        ("sin(x)*cos(x) + 3 + 1/x", "5/2", "7/2"),
        // Phases of different growth are independent.
        ("sin(x) + sin(x^2)", "-2", "2"),
    ]);
}

#[test]
fn bounds_beside_vanishing_terms_are_attained() {
    attains(&[("sin(x + 1/x) + cos(x)/log(x)", "-1", "1")]);
}

#[test]
fn a_wrong_bound_is_not_verified() {
    with_ctx(|ctx| {
        let mut points = found(ctx, "sin(x) + cos(x)").unwrap();
        points.superior = parse(ctx, "2");
        assert!(!verify(ctx, &points)?);
        Ok(())
    });
}

/// `J₀(x) ~ √(2/(πx))·cos(x - π/4)` (DLMF 10.17.3).
#[test]
fn the_amplitude_of_a_bessel_function() {
    with_ctx(|ctx| {
        let points = found(ctx, "sqrt(x)*bessel_first_kind(x, 0)").unwrap();
        let square = ctx.multiply(points.superior, points.superior)?;
        assert!(equal(ctx, square, parse(ctx, "2/pi")));
        Ok(())
    });
}

/// Waves of one growth need the extrema of a trigonometric polynomial, or
/// Kronecker's theorem.
#[test]
fn waves_of_one_growth_are_undecided() {
    with_ctx(|ctx| {
        for input in [
            "sin(x) + sin(2*x)",
            "sin(x) + sin(sqrt(2)*x)",
            "x*(1 + sin(x))",
            "1/(2 + sin(x))",
        ] {
            assert!(found(ctx, input).is_none(), "{input}");
        }
        Ok(())
    });
}

fn limits_are(rows: &[(&str, &str)]) {
    for &(input, answer) in rows {
        let got = real_limit(input, "infinity", LimitSide::Both);
        assert_eq!(got, answer, "{input}");
    }
}

#[test]
fn limits_of_growing_oscillating_functions() {
    limits_are(&[
        ("x + sin(x)", "∞"),
        ("x*(2 + sin(x))", "∞"),
        (
            "x*sin(x)",
            "no_limit(x·sin(x), x, ∞, oscillation_bounds(-∞, ∞))",
        ),
    ]);
}

#[test]
fn limits_of_decaying_oscillating_functions() {
    limits_are(&[
        ("x*sin(1/x) + sin(x)/x", "1"),
        ("bessel_first_kind(x, 0)", "0"),
    ]);
}

/// The zeros of `J₀` lie arbitrarily far out.
#[test]
fn a_growing_factor_does_not_hide_the_zeros() {
    let got = real_limit(
        "exp(x)*bessel_first_kind(x, 0)",
        "infinity",
        LimitSide::Both,
    );
    assert!(got.starts_with("no_limit("), "{got}");
}

/// The amplitude is 0 only where both coefficients are.
#[test]
fn a_wave_with_parameters_needs_one_condition() {
    let got = limit_declared(
        &[("x", "Reals"), ("a", "Reals"), ("b", "Reals")],
        "a*sin(x) + b*cos(x)",
        "infinity",
        LimitSide::Both,
    );
    assert_eq!(
        got,
        "Piecewise((no_limit(a·sin(x) + b·cos(x), x, ∞, \
         oscillation_bounds(-√(a² + b²), √(a² + b²))), a² + b² ≠ 0), \
         otherwise=limit(a·sin(x) + b·cos(x), x, ∞))"
    );
}

/// `|sin(log(-x))| ≥ sinh(π)` for positive `x`.
#[test]
fn a_wave_of_a_complex_argument_is_refused() {
    with_ctx(|ctx| {
        for input in ["sin(log(-x))", "cos(i*x)", "sin(x*(2 + i))/x"] {
            assert!(found(ctx, input).is_none(), "{input}");
        }
        Ok(())
    });
}

#[test]
fn an_undecided_answer_gives_a_reason() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let (e, x) = (parse(ctx, "1/sin(x)"), parse(ctx, "x"));
        let answer = oscillation::limit_points(ctx, e, x, Approach::Infinity)?;
        assert!(matches!(
            answer,
            LimitPointsAnswer::Undecided { reason } if !reason.is_empty()
        ));
        Ok(())
    });
}

/// `sin(x²)` at the integers is another question than along the reals.
#[test]
fn a_sequence_has_no_limit_points_from_the_function() {
    with_ctx(|ctx| {
        declare(ctx, &[("n", "Integers")]);
        let (e, n) = (parse(ctx, "sin(n^2)"), parse(ctx, "n"));
        let answer = limit_points(ctx, e, n, Approach::Infinity)?;
        assert!(matches!(answer, LimitPointsAnswer::Undecided { .. }));
        Ok(())
    });
}
