//! Recorded constructions cite only theorems of the Lean library, and the
//! exact checker refutes none of them.

use verin_checking::{RecordedStep, check_step, record};
use verin_format::theorems::is_known_theorem;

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
            for source in ["sinh(5*pi*I/2)", "cosh(4*pi*I/3)", "tanh(5*pi*I/4)"] {
                verin_parsing::parse(ctx, source, false)?;
            }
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
            "Verin.Rules.expLog",
            "Verin.Rules.expOne",
            "Verin.Rules.logExpReal",
            "Verin.Rules.logMinusOne",
            "Verin.Rules.sinSupplement",
            "Verin.Rules.sinPiDivSix",
            "Verin.Rules.cosNegate",
            "Verin.Rules.tanPeriodic",
            "Verin.Rules.tanPiDivThree",
            "Verin.Rules.sinAntiperiodic",
            "Verin.Rules.sinhImaginary",
            "Verin.Rules.coshImaginary",
            "Verin.Rules.tanhImaginary",
            "Verin.Rules.expMinusOnePower",
            "Verin.Rules.imaginaryUnit",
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
            "arctan(x=-1, y=1)",
            "arctan(x=-1, y=-1)",
            "arctan(x=0, y=2)",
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
                verin_parsing::parse(ctx, text, false)?;
            }
            let arctan_xy = ctx.registry().function("arctan_xy").unwrap();
            ctx.construct(arctan_xy, &[p, r])?;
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
            "Verin.Rules.arcsinSin",
            "Verin.Rules.arcsinNegate",
            "Verin.Rules.arccosCos",
            "Verin.Rules.arccosNegate",
            "Verin.Rules.arctanTan",
            "Verin.Rules.arctanXYUpperLeft",
            "Verin.Rules.arctanXYLowerLeft",
            "Verin.Rules.arctanXYUp",
            "Verin.Rules.arctanXYRightHalf",
            "Verin.Rules.arcoshCos",
            "Verin.Rules.cosSupplement",
            "Verin.Rules.artanhNegate",
            "Verin.Rules.arsinhNegate",
            "Verin.Rules.sinhNegate",
            "Verin.Rules.coshNegate",
            "Verin.Rules.tanhNegate",
            "Verin.Rules.coshLog",
            "Verin.Rules.sinhLog",
            "Verin.Rules.tanhLog",
            "Verin.Rules.sinArcsin",
            "Verin.Rules.cosArccos",
            "Verin.Rules.tanArctan",
            "Verin.Rules.sinhArsinh",
            "Verin.Rules.coshArcosh",
            "Verin.Rules.tanhArtanh",
        ] {
            assert!(
                cited.iter().any(|name| name == expected),
                "{expected} not cited"
            );
        }
        Ok(())
    })
}

/// `∫ t in 0..0, f t = 0` holds for every `f`, so it says nothing about li:
/// the value at zero rests on the limit from the right.
#[test]
fn logarithmic_integral_at_zero_cites_its_limit() {
    with_ctx(|ctx| {
        let (value, recording) = record(ctx, |ctx| {
            verin_parsing::parse(ctx, "logarithmic_integral(0)", false)
        });
        assert_eq!(value?, int(ctx, 0));
        assert!(recording.steps().iter().any(|step| matches!(
            step,
            RecordedStep::Construction(step) if step
                .theorems
                .iter()
                .any(|t| &*t.0 == "Verin.Rules.logarithmicIntegralTendstoZero")
        )));
        Ok(())
    })
}
