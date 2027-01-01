//! Watson's lemma and Laplace's method.

use verin_calculus::asymptotics::integrals::{
    Answer, IntegralExpansion, ParameterIntegral, integral_expansion, verify,
};

use super::equal;
use crate::engine::*;
use crate::support::{declare, parse, with_ctx};

fn integral(
    ctx: &Ctx<'_>,
    integrand: &str,
    from: Option<&str>,
    to: Option<&str>,
) -> ParameterIntegral {
    declare(ctx, &[("t", "Reals"), ("L", "PositiveReals")]);
    let number = |text: &str| {
        let e = parse(ctx, text);
        match ctx.view(e).unwrap() {
            NodeView::Integer(n) => Rational::from_integer(n.clone()),
            NodeView::Rational(q) => q.clone(),
            other => panic!("{other:?}"),
        }
    };
    ParameterIntegral {
        integrand: parse(ctx, integrand),
        variable: parse(ctx, "t"),
        from: from.map(number),
        to: to.map(number),
        parameter: parse(ctx, "L"),
    }
}

fn expanded(ctx: &Ctx<'_>, integral: &ParameterIntegral, count: usize) -> IntegralExpansion {
    match integral_expansion(ctx, integral, count).unwrap() {
        Answer::Expansion(expansion) => *expansion,
        Answer::Incomplete { reason } => panic!("{reason}"),
    }
}

/// Checks the terms and the certificate.
fn gives(integrand: &str, from: Option<&str>, to: Option<&str>, terms: &[&str], remainder: &str) {
    with_ctx(|ctx| {
        let integral = integral(ctx, integrand, from, to);
        let found = expanded(ctx, &integral, terms.len());
        assert_eq!(found.terms.len(), terms.len(), "{integrand}");
        for (term, expected) in found.terms.iter().zip(terms) {
            assert!(
                equal(ctx, *term, parse(ctx, expected)),
                "{integrand}: {expected}"
            );
        }
        assert!(
            equal(ctx, found.remainder, parse(ctx, remainder)),
            "{integrand}"
        );
        assert!(verify(ctx, &integral, &found.certificate)?, "{integrand}");
        Ok(())
    });
}

#[test]
fn watsons_lemma() {
    gives(
        "exp(-L*t)/(1 + t)",
        Some("0"),
        None,
        &["1/L", "-1/L^2", "2/L^3"],
        "1/L^4",
    );
    // Only the behavior at 0 counts, not the other end.
    gives(
        "exp(-L*t)/(1 + t)",
        Some("0"),
        Some("1/100"),
        &["1/L", "-1/L^2"],
        "1/L^3",
    );
}

#[test]
fn watsons_lemma_with_a_branch_point() {
    gives(
        "exp(-L*t)*t^(-1/2)/(1 + t)",
        Some("0"),
        None,
        &["sqrt(pi)/L^(1/2)", "-sqrt(pi)/(2*L^(3/2))"],
        "L^(-5/2)",
    );
}

/// The moments of a Gaussian: odd terms cancel.
#[test]
fn an_interior_maximum() {
    gives(
        "exp(-L*t^2)/(1 + t^2)",
        None,
        None,
        &["sqrt(pi)/L^(1/2)", "-sqrt(pi)/(2*L^(3/2))"],
        "L^(-5/2)",
    );
}

#[test]
#[ignore = "slow: more terms of the local series"]
fn higher_terms_at_an_interior_maximum() {
    gives(
        "exp(-L*t^2)/(1 + t^2)",
        None,
        None,
        &[
            "sqrt(pi)/L^(1/2)",
            "-sqrt(pi)/(2*L^(3/2))",
            "3*sqrt(pi)/(4*L^(5/2))",
        ],
        "L^(-7/2)",
    );
    gives(
        "exp(-L*(t^2 + t^3))",
        Some("-1/2"),
        Some("2"),
        &["sqrt(pi)/L^(1/2)", "15*sqrt(pi)/(16*L^(3/2))"],
        "L^(-5/2)",
    );
}

#[test]
fn a_maximum_at_the_upper_end() {
    gives(
        "exp(L*t)*t",
        Some("0"),
        Some("1"),
        &["exp(L)/L", "-exp(L)/L^2"],
        "exp(L)/L^20",
    );
}

#[test]
fn hypotheses_that_fail_are_refused() {
    with_ctx(|ctx| {
        for (integrand, from, to) in [
            // t² + t³ is 0 both at -1 and at 0.
            ("exp(-L*(t^2 + t^3))", Some("-1"), Some("2")),
            // A pole inside, and one at the minimum.
            ("exp(-L*t)/(1 - t)", Some("0"), Some("2")),
            ("exp(-L*t)/t", Some("0"), Some("2")),
            // Not integrable at 0.
            ("exp(-L*t)*t^(-3/2)", Some("0"), None),
            // Each power is integrable at 1, but not their product.
            (
                "exp(-L*t)*(1 - t)^(-2/3)*(1 - t^2)^(-2/3)",
                Some("0"),
                Some("1"),
            ),
            // The exponent has no largest value.
            ("exp(-L*t)", None, Some("0")),
            // The minimum is not rational.
            ("exp(-L*(t^3 - 6*t))", Some("0"), None),
        ] {
            let integral = integral(ctx, integrand, from, to);
            let answer = integral_expansion(ctx, &integral, 2)?;
            assert!(matches!(answer, Answer::Incomplete { .. }), "{integrand}");
        }
        Ok(())
    });
}

#[test]
fn a_changed_certificate_is_not_verified() {
    with_ctx(|ctx| {
        let integral = integral(ctx, "exp(-L*t)/(1 + t)", Some("0"), None);
        let found = expanded(ctx, &integral, 2);
        let mut wrong = found.certificate.clone();
        wrong.sides[0].1[1] = Rational::ONE;
        assert!(!verify(ctx, &integral, &wrong)?);
        let mut elsewhere = found.certificate;
        elsewhere.minimum = Rational::ONE;
        assert!(!verify(ctx, &integral, &elsewhere)?);
        Ok(())
    });
}
