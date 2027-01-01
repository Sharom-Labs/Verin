//! Trager's algorithm on expressions, by itself and as the last method of
//! `integrate`. An elementary answer has passed the derivative check.

use verin_integration::{
    AlgebraicAnswer, LegendreAnswer, Limits, Scope, integrate_algebraic_function,
    integrate_in_legendre_form,
};

use crate::engine::*;
use crate::support::{
    declare, integrate_with, parse, real_integral, text, with_ctx, with_plain_ctx,
};
use verin_kernel::ErrorKind;

fn answer(ctx: &Ctx<'_>, input: &str) -> Result<AlgebraicAnswer, Error> {
    let e = parse(ctx, input);
    let x = parse(ctx, "x");
    integrate_algebraic_function(ctx, e, x, &Limits::default())
}

#[test]
#[ignore = "slow: integrate six functions and check them"]
fn elementary_integrals_along_a_real_variable() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for input in [
            "x^2/sqrt(x^3 + 1)",
            "1/(x*sqrt(x^3 + 1))",
            "1/sqrt(1 - x^2)",
            "sqrt(x + 1)/x",
            "1/(sqrt(x)*sqrt(x + 1))",
            "1/(x + sqrt(x^2 + 1))",
        ] {
            let found = answer(ctx, input)?;
            assert!(
                matches!(found, AlgebraicAnswer::Elementary(_)),
                "{input}: {found:?}"
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: integrate and check"]
fn a_real_form_is_guarded_by_its_radicands() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let AlgebraicAnswer::Elementary(found) = answer(ctx, "1/(x*sqrt(x^3 + 1))")? else {
            panic!("the integral is elementary");
        };
        let NodeView::Guarded { conditions, .. } = ctx.view(found)? else {
            panic!("the answer has conditions");
        };
        assert!(conditions.contains(&parse(ctx, "x^3 + 1 > 0")));
        Ok(())
    });
}

#[test]
#[ignore = "slow: three proofs"]
fn integrals_that_are_not_elementary() {
    with_plain_ctx(|ctx| {
        for input in [
            "1/sqrt(x^3 + 1)",
            "x/sqrt(x^3 + 1)",
            "1/(x*sqrt(x^4 + x + 1))",
        ] {
            let found = answer(ctx, input)?;
            assert!(
                matches!(
                    &found,
                    AlgebraicAnswer::NotElementary { scope: Scope::Where(conditions), .. }
                        if conditions.is_empty()
                ),
                "{input}: {found:?}"
            );
        }
        Ok(())
    });
}

#[test]
fn what_is_not_read_or_not_decided_says_so() {
    with_plain_ctx(|ctx| {
        for input in ["sin(x)", "x^a", "sqrt(sin(a) + log(x))"] {
            assert!(matches!(answer(ctx, input)?, AlgebraicAnswer::NotRead));
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: integrate with letters"]
fn letters_and_other_constants() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("a", "Reals"), ("b", "Reals")]);
        for input in [
            "sqrt(x + a)",
            "1/sqrt(x^2 + a)",
            "x^2/sqrt(a*x^3 + b)",
            "sqrt(2)*sqrt(x)",
            "1/sqrt(x + sin(a))",
        ] {
            let found = answer(ctx, input)?;
            assert!(
                matches!(found, AlgebraicAnswer::Elementary(_)),
                "{input}: {found:?}"
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: proofs with letters"]
fn a_proof_with_letters_names_the_values_it_leaves_out() {
    with_plain_ctx(|ctx| {
        let found = answer(ctx, "1/sqrt(x^3 + a)")?;
        let AlgebraicAnswer::NotElementary {
            scope: Scope::Where(conditions),
            ..
        } = found
        else {
            panic!("the integral is not elementary for a ≠ 0: {found:?}");
        };
        // For a = 0 it is −2/√x.
        assert!(conditions.contains(&parse(ctx, "a != 0")));
        // Chebyshev's integral is elementary for a = 71.
        let found = answer(ctx, "x/sqrt(x^4 + 10*x^2 - 96*x - a)")?;
        assert!(matches!(
            found,
            AlgebraicAnswer::NotElementary {
                scope: Scope::Symbols,
                ..
            }
        ));
        // sin(1) and cos(1) are not independent, which nothing here knows.
        let found = answer(ctx, "1/sqrt(x^3 + sin(1)*x + cos(1))")?;
        assert!(matches!(found, AlgebraicAnswer::DependentConstants));
        Ok(())
    });
}

fn legendre(ctx: &Ctx<'_>, input: &str) -> Result<LegendreAnswer, Error> {
    let e = parse(ctx, input);
    let x = parse(ctx, "x");
    integrate_in_legendre_form(ctx, e, x)
}

#[test]
#[ignore = "slow: reduce and check five elliptic integrals"]
fn elliptic_integrals_in_normal_forms() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for (input, count) in [
            ("1/sqrt(1 - x^4)", 1),
            ("x^2/sqrt(1 - x^4)", 1),
            ("1/sqrt((1 - x^2)*(4 - x^2))", 2),
            ("1/((x - 3)*sqrt(x^4 + 3*x^2 + 2))", 1),
            ("(1 + x)/sqrt(x^6 + 2*x^2 + 1)", 1),
        ] {
            let found = legendre(ctx, input)?;
            assert!(
                matches!(&found, LegendreAnswer::Pieces(pieces) if pieces.len() == count),
                "{input}: {found:?}"
            );
        }
        for input in ["1/sqrt(x^3 + a)", "sin(x)", "1/(sqrt(x) + sqrt(x^3 + 1))"] {
            assert!(matches!(legendre(ctx, input)?, LegendreAnswer::NotRead));
        }
        assert!(matches!(
            legendre(ctx, "1/sqrt(x^5 + 1)")?,
            LegendreAnswer::Refused(_)
        ));
        Ok(())
    });
}

#[test]
#[ignore = "slow: a curve of degree 8"]
fn dependent_roots_are_not_decided() {
    with_plain_ctx(|ctx| {
        // One curve for each choice of the branches.
        assert!(matches!(
            answer(ctx, "sqrt(x)*sqrt(x^2 + x)*sqrt(x + 1)")?,
            AlgebraicAnswer::Incomplete(_)
        ));
        Ok(())
    });
}

/// Chebyshev's integral, one of Goursat's, and a sum whose terms are not
/// elementary by themselves. No other method finds these.
#[test]
#[ignore = "slow: integrate with every method"]
fn integrate_finds_logarithms_of_algebraic_functions() {
    for (input, expected) in [
        (
            "x/sqrt(x^4 + 10*x^2 - 96*x - 71)",
            "log(|x⁸ + 20·x⁶ - 128·x⁵ + 54·x⁴ - 1408·x³ + 3124·x² + (x⁶ + 15·x⁴ - 80·x³ \
             + 27·x² - 528·x + 781)·√(x⁴ + 10·x² - 96·x - 71) + 10001|)/8  \
             (x⁴ + 10·x² - 96·x - 71 > 0)",
        ),
        (
            "(x^2 - 1)/(x*sqrt(x^4 + x^3 + x^2 + x + 1))",
            "log(|2·√(x⁴ + x³ + x² + x + 1)/x + (2·x² + x + 2)/x|)  \
             (x⁴ + x³ + x² + x + 1 > 0)",
        ),
        (
            "x/sqrt(x^4 + 8*x + 8) + 1/(2*sqrt(x^4 + 8*x + 8))",
            "log(|x⁴ - 2·x³ + 2·x² + 4·x - (-x² + 2·x - 2)·√(x⁴ + 8·x + 8) - 4|)/4  \
             (x⁴ + 8·x + 8 > 0)",
        ),
    ] {
        assert_eq!(real_integral(input), expected, "{input}");
    }
}

/// The first factor is 1 for `b ≠ 0` and undefined for `b = 0`. It cancels
/// when the integrand is read.
#[test]
#[ignore = "slow: integrate with every method"]
fn a_cancelled_parameter_keeps_its_condition() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("b", "Reals")]);
        let needed = parse(ctx, "b != 0");
        for input in [
            "((log(b) + 1)^2 - log(b)^2 - 2*log(b))*(x^2 - 1)/(x*sqrt(x^4 + x^2 + 1))",
            "((log(b) + 1)^2 - log(b)^2 - 2*log(b))*x^2/sqrt(x^3 + 1)",
        ] {
            let AlgebraicAnswer::Elementary(found) = answer(ctx, input)? else {
                panic!("the integral is elementary");
            };
            let NodeView::Guarded { conditions, .. } = ctx.view(found)? else {
                panic!("the answer has conditions");
            };
            assert!(conditions.contains(&needed), "{}", text(ctx, found));
        }
        let e = parse(
            ctx,
            "((log(b) + 1)^2 - log(b)^2 - 2*log(b))*(x^2 - 1)/(x*sqrt(x^4 + x^3 + x^2 + x + 1))",
        );
        let found = integrate_with(ctx, e, "x", "auto")?;
        assert!(text(ctx, found).contains("b ≠ 0"));
        Ok(())
    });
}

/// `∫ dx/√(x² + a)` at `a = 0` is undefined where its logarithm is.
#[test]
#[ignore = "slow: integrate with letters"]
fn an_answer_is_undefined_where_it_fails() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        let AlgebraicAnswer::Elementary(found) = answer(ctx, "1/sqrt(x^2 + a)")? else {
            panic!("the integral is elementary");
        };
        let values = [
            (parse(ctx, "a"), parse(ctx, "0")),
            (parse(ctx, "x"), parse(ctx, "-1")),
        ];
        let Err(error) = ctx.substitute(found, &values, Default::default()) else {
            panic!("the logarithm of 0 has no value");
        };
        assert!(matches!(error.kind, ErrorKind::Undefined { .. }));
        Ok(())
    });
}
