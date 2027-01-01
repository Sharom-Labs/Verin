//! Piecewise values at points: recorded canonical-form steps check, and a
//! claim that chooses the wrong branch is refuted.

use verin_checking::{RecordedStep, check_claim, check_step, record};
use verin_kernel::*;

use super::is_refuted;
use crate::support::*;

fn truth(ctx: &Ctx<'_>) -> Expr {
    ctx.construct_builtin(BuiltinFunction::True, &[]).unwrap()
}
fn piecewise(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Expr, Error> {
    ctx.construct_builtin(BuiltinFunction::Piecewise, arguments)
}

#[test]
fn canonical_form_steps_check_at_points() {
    with_ctx(|ctx| {
        let (x, y) = (member(ctx, "x", "Reals"), member(ctx, "y", "Reals"));
        let (one, two) = (int(ctx, 1), int(ctx, 2));
        let (record_result, recording) = record(ctx, |ctx| -> Result<(), Error> {
            let c = relation(ctx, BuiltinFunction::Greater, x, one);
            let d = relation(ctx, BuiltinFunction::Less, y, one);
            let never = relation(ctx, BuiltinFunction::Less, two, one);
            piecewise(ctx, &[y, never, x, c, x, d, two, truth(ctx)])?;
            let inner = piecewise(ctx, &[x, d, y, truth(ctx)])?;
            piecewise(ctx, &[inner, c, two, truth(ctx)])?;
            Ok(())
        });
        record_result?;
        let mut cited = Vec::new();
        for step in recording.steps() {
            let RecordedStep::Construction(step) = step else {
                continue;
            };
            let level = check_step(ctx, &step)?;
            assert_eq!(
                level,
                EvidenceLevel::NumericallyChecked,
                "{:?}",
                step.theorems
            );
            cited.extend(step.theorems.iter().map(|t| t.0.to_string()));
        }
        for name in [
            "piecewiseDropFalse",
            "piecewiseMergeAdjacent",
            "piecewiseSpliceTotal",
        ] {
            assert!(
                cited.contains(&format!("Verin.Rules.{name}")),
                "{name}: {cited:?}"
            );
        }
        Ok(())
    });
}

#[test]
fn a_claim_choosing_the_wrong_branch_is_refuted() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", "Reals");
        let zero = int(ctx, 0);
        let positive = relation(ctx, BuiltinFunction::Greater, x, zero);
        let e = piecewise(ctx, &[x, positive, int(ctx, 5), truth(ctx)])?;
        let wrong = piecewise(ctx, &[int(ctx, 5), positive, x, truth(ctx)])?;
        let claim = relation(ctx, BuiltinFunction::Equal, e, wrong);
        assert!(is_refuted(check_claim(ctx, claim)));
        let right = relation(ctx, BuiltinFunction::Equal, e, e);
        assert!(!is_refuted(check_claim(ctx, right)));
        Ok(())
    });
}

#[test]
fn a_later_test_whose_condition_fails_leaves_the_value_undefined() {
    use BuiltinFunction as F;
    with_ctx(|ctx| {
        let (x, y) = (member(ctx, "x", "Reals"), member(ctx, "y", "Reals"));
        let (one, two, three) = (int(ctx, 1), int(ctx, 2), int(ctx, 3));
        let negative = relation(ctx, F::Less, x, int(ctx, -100));
        let small = relation(ctx, F::Less, x, int(ctx, 100));
        let positive = relation(ctx, F::Greater, y, int(ctx, 0));
        let guarded = ctx.guarded(small, &[positive])?;
        let both = ctx.construct_builtin(F::And, &[small, positive])?;
        let with = |test| piecewise(ctx, &[one, negative, two, test, three, truth(ctx)]).unwrap();
        // For `-100 ≤ x < 100` and `y ≤ 0` the guarded test has no value, so
        // the fallback is not reached.
        let wrong = relation(ctx, F::Equal, with(both), with(guarded));
        assert!(is_refuted(check_claim(ctx, wrong)));
        let right = relation(ctx, F::Equal, with(guarded), with(small));
        assert!(!is_refuted(check_claim(ctx, right)));
        Ok(())
    });
}

#[test]
fn the_negation_of_an_undefined_condition_does_not_hold() {
    use BuiltinFunction as F;
    with_ctx(|ctx| {
        let (x, y) = (member(ctx, "x", "Reals"), member(ctx, "y", "Reals"));
        let (one, two) = (int(ctx, 1), int(ctx, 2));
        // 1/((1 + x)² - x² - 2x - 1), a pole that does not look it.
        let square = ctx.power(ctx.add(one, x)?, two)?;
        let expanded = ctx.add(ctx.add(ctx.power(x, two)?, ctx.multiply(two, x)?)?, one)?;
        let hidden = ctx.add(square, ctx.multiply(int(ctx, -1), expanded)?)?;
        let pole = ctx.power(hidden, int(ctx, -1))?;
        let integers = ctx.construct(ctx.registry().function("Integers").unwrap(), &[])?;
        let undefined = relation(ctx, F::Element, pole, integers);
        // Holds at every sample point.
        let bounded = relation(ctx, F::Less, y, int(ctx, 1000));
        for (connective, parts) in [
            (F::Not, &[undefined][..]),
            (F::Implies, &[undefined, bounded]),
            (F::Or, &[undefined, bounded]),
        ] {
            let condition = ctx.construct_builtin(connective, parts)?;
            let NodeView::Call { function, .. } = ctx.view(condition)? else {
                panic!("{connective:?} is not kept");
            };
            assert_eq!(function, connective.id());
            let guarded = ctx.guarded(one, &[condition])?;
            let claim = ctx.claim_call(F::Equal, &[one, guarded])?;
            assert!(is_refuted(check_claim(ctx, claim)));
        }
        Ok(())
    });
}

#[test]
fn an_undefined_part_after_an_undecided_one_does_not_refute() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", "Integers");
        let (one, two) = (int(ctx, 1), int(ctx, 2));
        // A cosine is never above 2, so the implication holds without
        // asking its second part, which is undefined at many integers.
        // Exactly, the cosine is not decided.
        let cosine = ctx.construct(
            ctx.registry().function("cos").unwrap(),
            &[ctx.add(x, fraction(ctx, 1, 2))?],
        )?;
        let never = ctx.claim_call(BuiltinFunction::Greater, &[cosine, two])?;
        let mut product = one;
        for k in -6..=6 {
            product = ctx.multiply(product, ctx.add(x, int(ctx, k))?)?;
        }
        let reciprocal = ctx.power(product, int(ctx, -1))?;
        let partial = ctx.claim_call(BuiltinFunction::Greater, &[reciprocal, int(ctx, 0)])?;
        let condition = ctx.claim_call(BuiltinFunction::Implies, &[never, partial])?;
        let value = piecewise(ctx, &[one, condition, two, truth(ctx)])?;
        let right = ctx.claim_call(BuiltinFunction::Equal, &[one, value])?;
        assert!(!is_refuted(check_claim(ctx, right)));
        let wrong = ctx.claim_call(BuiltinFunction::Equal, &[two, value])?;
        assert!(is_refuted(check_claim(ctx, wrong)));
        Ok(())
    });
}

#[test]
fn interval_membership_checks_the_bounds_and_open_endpoints() {
    with_ctx(|ctx| {
        let one = int(ctx, 1);
        let two = int(ctx, 2);
        let three = int(ctx, 3);
        for (point, left_open, right_open, expected_member) in [
            (one, true, false, false),
            (one, false, true, true),
            (two, false, true, false),
            (two, true, false, true),
            (three, false, false, false),
            (fraction(ctx, 3, 2), true, true, true),
        ] {
            let boundary = |open| {
                if open {
                    truth(ctx)
                } else {
                    ctx.claim_call(BuiltinFunction::False, &[]).unwrap()
                }
            };
            let interval = ctx.construct(
                ctx.registry().function("Interval").unwrap(),
                &[one, two, boundary(left_open), boundary(right_open)],
            )?;
            let condition = ctx.claim_call(BuiltinFunction::Element, &[point, interval])?;
            let guarded = ctx.guarded(one, &[condition])?;
            let claim = ctx.claim_call(BuiltinFunction::Equal, &[one, guarded])?;
            let evidence = check_claim(ctx, claim);
            if expected_member {
                assert_eq!(evidence?, EvidenceLevel::NumericallyChecked);
            } else {
                assert!(is_refuted(evidence));
            }
        }
        Ok(())
    });
}

#[test]
fn a_test_that_may_be_undefined_is_not_passed_over() {
    use BuiltinFunction as F;
    with_ctx(|ctx| {
        let (x, y) = (member(ctx, "x", "Reals"), member(ctx, "y", "Reals"));
        let (zero, two) = (int(ctx, 0), int(ctx, 2));
        let finite = ctx.registry().function("FiniteSet").unwrap();
        let set = ctx.construct(finite, &[zero, ctx.power(x, int(ctx, -1))?])?;
        let inside = ctx.claim_call(F::Element, &[zero, set])?;
        let negative = relation(ctx, F::Less, y, zero);
        let test = ctx.claim_call(F::And, &[inside, negative])?;
        // At `x = 0` there is no set, so the first test has no value and the
        // fallback is not reached, whatever `y` is.
        let value = piecewise(ctx, &[two, test, two, truth(ctx)])?;
        let claim = ctx.claim_call(F::Equal, &[two, value])?;
        assert!(check_claim(ctx, claim)? > EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
fn branches_without_a_common_domain_are_not_an_error() {
    use BuiltinFunction as F;
    with_ctx(|ctx| {
        let (x, y) = (member(ctx, "x", "Reals"), member(ctx, "y", "Reals"));
        let (zero, one) = (int(ctx, 0), int(ctx, 1));
        let test = relation(ctx, F::Greater, y, zero);
        let with = |condition| -> Result<Expr, Error> {
            let value = ctx.guarded(x, &[condition])?;
            piecewise(ctx, &[value, test, one, truth(ctx)])
        };
        // The first branches are defined for `x > 0` and for `x < 0`, so
        // their sum is defined nowhere.
        let positive = with(relation(ctx, F::Greater, x, zero))?;
        let negative = with(relation(ctx, F::Less, x, zero))?;
        let sum = ctx.add(positive, negative)?;
        let other = piecewise(ctx, &[x, test, int(ctx, 2), truth(ctx)])?;
        assert!(!verin_checking::exact_simplification(ctx, sum, other)?);
        Ok(())
    });
}
