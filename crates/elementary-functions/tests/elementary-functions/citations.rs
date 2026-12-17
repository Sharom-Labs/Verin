//! Recorded constructions cite only theorems of the Lean library, and the
//! exact checker refutes none of them.

use cedar_checking::{RecordedStep, check_step, record, theorems::is_known_theorem};

use super::*;

#[test]
#[ignore = "slow: records every rule"]
fn rules_cite_known_theorems() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let r = member(ctx, "r", "Reals");
        let (result, recording) = record(ctx, |ctx| -> Result<(), Error> {
            let i = i(ctx);
            let log = call(ctx, BuiltinFunction::Log, x)?;
            call(ctx, BuiltinFunction::Exp, log)?;
            call(ctx, BuiltinFunction::Exp, int(ctx, 1))?;
            let exp_r = call(ctx, BuiltinFunction::Exp, r)?;
            call(ctx, BuiltinFunction::Log, exp_r)?;
            call(ctx, BuiltinFunction::Log, int(ctx, -1))?;
            call(ctx, BuiltinFunction::Sin, pi_times(ctx, 5, 6))?;
            call(ctx, BuiltinFunction::Cos, pi_times(ctx, -1, 4))?;
            call(ctx, BuiltinFunction::Tan, pi_times(ctx, 4, 3))?;
            call(ctx, BuiltinFunction::Sin, ctx.add(x, pi_times(ctx, 3, 1))?)?;
            call(ctx, BuiltinFunction::Cos, negate(ctx, x))?;
            let turn = ctx.multiply(pi_times(ctx, 1, 2), i)?;
            call(ctx, BuiltinFunction::Exp, turn)?;
            Ok(())
        });
        result?;
        let mut cited = Vec::new();
        for step in recording.steps() {
            let RecordedStep::Construction(step) = step else {
                continue;
            };
            for theorem in &step.theorems {
                assert!(
                    is_known_theorem(&theorem.0),
                    "unknown theorem {}",
                    theorem.0
                );
                cited.push(theorem.0.to_string());
            }
            check_step(ctx, &step)?;
        }
        for expected in [
            "Cedar.Rules.expLog",
            "Cedar.Rules.expOne",
            "Cedar.Rules.logExpReal",
            "Cedar.Rules.logMinusOne",
            "Cedar.Rules.sinSupplement",
            "Cedar.Rules.sinPiDivSix",
            "Cedar.Rules.cosNegate",
            "Cedar.Rules.tanPeriodic",
            "Cedar.Rules.tanPiDivThree",
            "Cedar.Rules.sinAntiperiodic",
            "Cedar.Rules.expMinusOnePower",
            "Cedar.Rules.imaginaryUnit",
        ] {
            assert!(
                cited.iter().any(|name| name == expected),
                "{expected} not cited"
            );
        }
        Ok(())
    })
}
