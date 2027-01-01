//! Trager's algorithm on expressions, before any method of `integrate`
//! uses it. An elementary answer has passed the derivative check.

use verin_integration::{
    AlgebraicAnswer, LegendreAnswer, Limits, Scope, integrate_algebraic_function,
    integrate_in_legendre_form,
};

use crate::engine::*;
use crate::support::{declare, parse, with_plain_ctx};

fn answer(ctx: &Ctx<'_>, input: &str) -> Result<AlgebraicAnswer, Error> {
    let e = parse(ctx, input);
    let x = parse(ctx, "x");
    integrate_algebraic_function(ctx, e, x, &Limits::default())
}

#[test]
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
        // One curve for each choice of the branches.
        assert!(matches!(
            answer(ctx, "sqrt(x)*sqrt(x^2 + x)*sqrt(x + 1)")?,
            AlgebraicAnswer::Incomplete(_)
        ));
        Ok(())
    });
}

#[test]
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
