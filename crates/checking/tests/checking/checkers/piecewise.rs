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
