use verin_checking::checkers::checkers;
use verin_checking::{check_certificate, check_claim, check_step, first_refuted, rewrite_chain};
use verin_declarations::{Certification, operations};
use verin_kernel::*;

use crate::support::*;

mod enclosures;
mod lifted;
mod piecewise;
mod polynomial;
mod radicals;
mod rules;
mod simplification;
mod soundness;

pub(crate) fn is_refuted<T: std::fmt::Debug>(result: Result<T, Error>) -> bool {
    matches!(
        result,
        Err(Error {
            kind: ErrorKind::ClaimRefuted { .. },
            ..
        })
    )
}

fn power_step(arguments: Vec<Expr>, output: Expr, conditions: Vec<Expr>) -> ConstructionStep {
    ConstructionStep {
        function: BuiltinFunction::Power.id(),
        arguments,
        output,
        conditions,
        assumed: Vec::new(),
        theorems: vec![theorem("Verin.Rules.keep")],
    }
}

#[test]
fn trivial_claims_are_proved_for_all_values() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let claim = relation(ctx, BuiltinFunction::Equal, x, x);
        assert_eq!(check_claim(ctx, claim)?, EvidenceLevel::VerinProved);
        Ok(())
    });
}

#[test]
fn false_claims_are_refuted_with_a_counterexample() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let claim = relation(ctx, BuiltinFunction::Equal, ctx.add(x, int(ctx, 1))?, x);
        let error = check_claim(ctx, claim).unwrap_err();
        let ErrorKind::ClaimRefuted { counterexample, .. } = error.kind else {
            panic!("expected ClaimRefuted, got {error:?}")
        };
        assert!(counterexample.is_some());
        let constant = relation(ctx, BuiltinFunction::Equal, int(ctx, 2), int(ctx, 3));
        assert!(is_refuted(check_claim(ctx, constant)));
        Ok(())
    });
}

#[test]
fn true_claims_are_numerically_checked_with_exact_arithmetic() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let one = int(ctx, 1);
        let square = ctx.power(ctx.add(x, one)?, int(ctx, 2))?;
        let expanded = ctx.add(
            ctx.add(ctx.power(x, int(ctx, 2))?, ctx.multiply(int(ctx, 2), x)?)?,
            one,
        )?;
        let claim = relation(ctx, BuiltinFunction::Equal, square, expanded);
        assert_eq!(check_claim(ctx, claim)?, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
fn square_roots_of_squares_are_refuted_off_the_nonnegative_reals() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let t = member(ctx, "t", "NonnegativeReals");
        let half = fraction(ctx, 1, 2);
        let wrong = power_step(vec![ctx.power(x, int(ctx, 2))?, half], x, Vec::new());
        assert!(is_refuted(check_step(ctx, &wrong)));
        let right = power_step(vec![ctx.power(t, int(ctx, 2))?, half], t, Vec::new());
        assert_eq!(check_step(ctx, &right)?, EvidenceLevel::NumericallyChecked);
        assert_eq!(
            first_refuted(ctx, &[right.clone(), wrong.clone()])?,
            Some(1)
        );
        assert_eq!(first_refuted(ctx, &[right])?, None);
        Ok(())
    });
}

#[test]
fn powers_of_minus_one_are_checked_and_the_wrong_period_refuted() {
    with_ctx(|ctx| {
        let minus_one = int(ctx, -1);
        let (result, recording) = verin_checking::record(ctx, |ctx| -> Result<(), Error> {
            for (top, bottom) in [(3, 2), (-1, 2), (7, 2), (5, 3), (-1, 3), (4, 3), (13, 6)] {
                ctx.power(minus_one, fraction(ctx, top, bottom))?;
            }
            Ok(())
        });
        result?;
        let mut cited = Vec::new();
        for step in recording.steps() {
            let verin_checking::RecordedStep::Construction(step) = step else {
                continue;
            };
            let level = check_step(ctx, &step)?;
            assert!(
                matches!(
                    level,
                    EvidenceLevel::NumericallyChecked | EvidenceLevel::VerinProved
                ),
                "{level:?}"
            );
            cited.extend(step.theorems.iter().map(|t| t.0.to_string()));
        }
        for name in [
            "Verin.Rules.evenShiftMinusOne",
            "Verin.Rules.oddShiftMinusOne",
        ] {
            assert!(cited.iter().any(|c| c == name), "{name} not cited");
        }
        // Reducing modulo 1 instead of 2: (-1)^(3/2) is -I, not I.
        let i = ctx.power(minus_one, fraction(ctx, 1, 2))?;
        let wrong = power_step(vec![minus_one, fraction(ctx, 3, 2)], i, Vec::new());
        assert!(is_refuted(check_step(ctx, &wrong)));
        Ok(())
    });
}

#[test]
fn negative_bases_are_checked_and_the_negated_root_refuted() {
    with_ctx(|ctx| {
        let minus_one = int(ctx, -1);
        let (result, recording) = verin_checking::record(ctx, |ctx| -> Result<(), Error> {
            for (base, top, bottom) in [(-4, 1, 2), (-8, 1, 3), (-2, 1, 2), (-4, 3, 2)] {
                ctx.power(int(ctx, base), fraction(ctx, top, bottom))?;
            }
            let third = ctx.power(minus_one, fraction(ctx, 1, 3))?;
            ctx.power(third, fraction(ctx, 1, 2))?;
            let i = ctx.power(minus_one, fraction(ctx, 1, 2))?;
            ctx.power(ctx.multiply(minus_one, i)?, fraction(ctx, 1, 2))?;
            Ok(())
        });
        result?;
        let mut cited = Vec::new();
        for step in recording.steps() {
            let verin_checking::RecordedStep::Construction(step) = step else {
                continue;
            };
            let level = check_step(ctx, &step)?;
            assert!(
                matches!(
                    level,
                    EvidenceLevel::NumericallyChecked | EvidenceLevel::VerinProved
                ),
                "{level:?}"
            );
            cited.extend(step.theorems.iter().map(|t| t.0.to_string()));
        }
        for name in [
            "Verin.Rules.negativeBase",
            "Verin.Rules.reducedMinusOneTower",
            "Verin.Rules.negatedMinusOneTower",
        ] {
            assert!(cited.iter().any(|c| c == name), "{name} not cited");
        }
        // The sign does not come out of the root: (-4)^(1/2) is 2I, not -2.
        let wrong = power_step(
            vec![int(ctx, -4), fraction(ctx, 1, 2)],
            int(ctx, -2),
            Vec::new(),
        );
        assert!(is_refuted(check_step(ctx, &wrong)));
        // The principal cube root of -8 is not the real one.
        let real = power_step(
            vec![int(ctx, -8), fraction(ctx, 1, 3)],
            int(ctx, -2),
            Vec::new(),
        );
        assert!(is_refuted(check_step(ctx, &real)));
        Ok(())
    });
}

#[test]
fn steps_hold_only_where_their_conditions_do() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        // (x^2)^(1/2) = x needs x ≥ 0; with that condition the step holds.
        let condition = relation(ctx, BuiltinFunction::GreaterOrEqual, x, int(ctx, 0));
        let square = ctx.power(x, int(ctx, 2))?;
        let step = power_step(vec![square, fraction(ctx, 1, 2)], x, vec![condition]);
        assert_eq!(check_step(ctx, &step)?, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
fn certificates_citing_unknown_theorems_fail() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let mut step = power_step(vec![x, int(ctx, 1)], x, Vec::new());
        step.theorems = vec![theorem("Verin.Rules.noSuchTheorem")];
        let claim = relation(ctx, BuiltinFunction::Equal, x, x);
        let certificate = rewrite_chain(ctx, claim, &[step])?;
        assert_eq!(check_certificate(ctx, &certificate)?, EvidenceLevel::Failed);
        Ok(())
    });
}

#[test]
fn a_certificate_with_a_wrong_step_is_refuted() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let step = power_step(vec![x, int(ctx, 2)], x, Vec::new());
        let claim = relation(ctx, BuiltinFunction::Equal, x, x);
        let certificate = rewrite_chain(ctx, claim, &[step])?;
        assert!(is_refuted(check_certificate(ctx, &certificate)));
        Ok(())
    });
}

#[test]
fn operation_checkers_confirm_results_and_refute_wrong_ones() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let simplify = ctx.operation("simplify").unwrap();
        let [checker] = ctx.registry().checkers(simplify) else {
            panic!("expected one checker")
        };
        let input = [Value::Expr(x)];
        assert_eq!(
            checker(ctx, &input, &Value::Expr(x))?,
            EvidenceLevel::VerinProved
        );
        let wrong = Value::Expr(ctx.multiply(int(ctx, 2), x)?);
        assert!(is_refuted(checker(ctx, &input, &wrong)));

        let assume = ctx.operation("assume").unwrap();
        let [checker] = ctx.registry().checkers(assume) else {
            panic!("expected one checker")
        };
        let root = ctx.power(ctx.power(x, int(ctx, 2))?, fraction(ctx, 1, 2))?;
        let condition = relation(ctx, BuiltinFunction::GreaterOrEqual, x, int(ctx, 0));
        let result = crate::support::assume(ctx, root, condition)?;
        let inputs = [Value::Expr(root), Value::Expr(condition)];
        assert_eq!(
            checker(ctx, &inputs, &Value::Expr(result))?,
            EvidenceLevel::NumericallyChecked
        );
        // Dropping the condition's guard is wrong where x < 0.
        assert!(is_refuted(checker(ctx, &inputs, &Value::Expr(x))));
        Ok(())
    });
}

#[test]
fn every_declared_certificate_kind_and_checker_is_registered() {
    let _test = verin_test_support::start();
    let registry = registry();
    for operation in operations() {
        let Certification::Kind { kind, checker } = operation.certificate else {
            continue;
        };
        assert!(
            registry.certificate_kind(kind).is_some(),
            "{kind} is not registered"
        );
        assert!(
            checkers().any(|pair| pair == (operation.name, checker)),
            "{} has no {checker} checker",
            operation.name
        );
        let id = registry.operation(operation.name).unwrap();
        assert!(!registry.checkers(id).is_empty());
    }
}
