//! Recorded constructions cite only theorems of the Lean library, and the
//! exact checker refutes none of them.

use cedar_checking::{RecordedStep, check_step, record};
use cedar_format::theorems::is_known_theorem;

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

/// The inverse trigonometric and hyperbolic rules cite known theorems, and
/// each recorded step checks at sample points through the enclosures.
#[test]
#[ignore = "slow: records and checks every inverse-function rule"]
fn inverse_function_rules_cite_known_theorems_and_check() {
    with_ctx(|ctx| {
        let r = member(ctx, "r", "Reals");
        let p = member(ctx, "p", "PositiveReals");
        let texts = [
            "arcsin(1/2)",
            "arcsin(-x)",
            "arccos(-sqrt(2)/2)",
            "arccos(-1/3)",
            "arctan(sqrt(3))",
            "arctan(-x)",
            "arctan2(1, -1)",
            "arctan2(-1, -1)",
            "arctan2(2, 0)",
            "arcosh(-1/2)",
            "artanh(-x)",
            "arsinh(-x)",
            "sinh(-x)",
            "cosh(-x)",
            "tanh(-x)",
            "cosh(log(2))",
            "sinh(log(3))",
            "tanh(log(2))",
            "sin(arcsin(x))",
            "cos(arccos(x))",
            "tan(arctan(x))",
            "sinh(arsinh(x))",
            "cosh(arcosh(x))",
            "tanh(artanh(x))",
        ];
        let (result, recording) = record(ctx, |ctx| -> Result<(), Error> {
            for text in texts {
                cedar_parsing::parse(ctx, text, false)?;
            }
            let arctan2 = ctx.registry().function("arctan2").unwrap();
            ctx.construct(arctan2, &[r, p])?;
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
            "Cedar.Rules.arcsinSin",
            "Cedar.Rules.arcsinNegate",
            "Cedar.Rules.arccosCos",
            "Cedar.Rules.arccosNegate",
            "Cedar.Rules.arctanTan",
            "Cedar.Rules.arctan2UpperLeft",
            "Cedar.Rules.arctan2LowerLeft",
            "Cedar.Rules.arctan2Up",
            "Cedar.Rules.arctan2RightHalf",
            "Cedar.Rules.arcoshCos",
            "Cedar.Rules.cosSupplement",
            "Cedar.Rules.artanhNegate",
            "Cedar.Rules.arsinhNegate",
            "Cedar.Rules.sinhNegate",
            "Cedar.Rules.coshNegate",
            "Cedar.Rules.tanhNegate",
            "Cedar.Rules.coshLog",
            "Cedar.Rules.sinhLog",
            "Cedar.Rules.tanhLog",
            "Cedar.Rules.sinArcsin",
            "Cedar.Rules.cosArccos",
            "Cedar.Rules.tanArctan",
            "Cedar.Rules.sinhArsinh",
            "Cedar.Rules.coshArcosh",
            "Cedar.Rules.tanhArtanh",
        ] {
            assert!(
                cited.iter().any(|name| name == expected),
                "{expected} not cited"
            );
        }
        Ok(())
    })
}
