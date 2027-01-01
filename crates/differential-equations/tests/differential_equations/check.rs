use verin_differential_equations::check::{Vanishing, Verdict, vanishing, verify};

use crate::support::{equation, explicit, parse, text, with_ctx, with_solver};

#[test]
fn identities_are_proved() {
    with_ctx(|ctx| {
        // Declares the real symbols.
        equation(ctx, "p");
        for e in [
            "(x + 1)^2 - x^2 - 2*x - 1",
            "exp(2*x) - exp(x)^2",
            "sin(x)^2 + cos(x)^2 - 1",
            "sin(2*x) - 2*sin(x)*cos(x)",
            "cosh(x)^2 - sinh(x)^2 - 1",
            "sqrt(x^2 + 1)^2 - x^2 - 1",
            "1/(sqrt(x^2 + 1) - x) - sqrt(x^2 + 1) - x",
            "abs(x)^2 - x^2",
        ] {
            let found = vanishing(ctx, parse(ctx, e))?;
            assert!(
                matches!(&found, Vanishing::Under { conditions, .. } if conditions.is_empty()),
                "{e}: {found:?}"
            );
        }
        for e in ["x", "sin(x) - cos(x)", "sqrt(x^2 + 1) - x", "exp(x) - 1"] {
            let found = vanishing(ctx, parse(ctx, e))?;
            assert!(matches!(found, Vanishing::Unknown), "{e}: {found:?}");
        }
        Ok(())
    });
}

/// `y = x²/4` solves `y' = √y` only for `x ≥ 0`, and the check says so.
#[test]
fn a_root_of_a_square_gives_its_sign_as_a_condition() {
    with_ctx(|ctx| {
        let equation = equation(ctx, "p - sqrt(y)");
        with_solver(ctx, |solver| {
            let verdict = verify(solver, &equation, &explicit(ctx, "x^2/4"))?;
            let Verdict::Holds(certificate) = verdict else {
                panic!("{verdict:?}");
            };
            let conditions: Vec<String> = certificate
                .conditions
                .iter()
                .map(|condition| text(ctx, *condition))
                .collect();
            assert_eq!(conditions.len(), 1, "{conditions:?}");
            assert!(conditions[0].contains('x'), "{conditions:?}");
            Ok(())
        })
    });
}

#[test]
fn what_is_not_a_solution_is_not_accepted() {
    with_ctx(|ctx| {
        for (left, value) in [
            ("p - y", "x"),
            ("p - y", "exp(2*x)"),
            ("p - y^2", "1/x"),
            ("q + y", "sinh(x)"),
            // Defined nowhere: the denominator is zero on the solution.
            ("p - 1/y", "0"),
        ] {
            let equation = equation(ctx, left);
            with_solver(ctx, |solver| {
                let verdict = verify(solver, &equation, &explicit(ctx, value))?;
                assert!(!matches!(verdict, Verdict::Holds(_)), "{left}, {value}");
                Ok(())
            })?;
        }
        Ok(())
    });
}
