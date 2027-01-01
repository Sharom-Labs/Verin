//! Trager's algorithm on expressions, before any method of `integrate`
//! uses it. An elementary answer has passed the derivative check.

use verin_integration::{AlgebraicAnswer, Limits, integrate_algebraic_function};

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
                matches!(found, AlgebraicAnswer::NotElementary(_)),
                "{input}: {found:?}"
            );
        }
        Ok(())
    });
}

#[test]
fn what_is_not_read_or_not_decided_says_so() {
    with_plain_ctx(|ctx| {
        for input in ["sqrt(x + a)", "sin(x)", "sqrt(2)*sqrt(x)", "x^a"] {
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
