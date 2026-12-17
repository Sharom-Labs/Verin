//! The elementary-function rules' recorded steps are checked with boxes:
//! each at `NumericallyChecked` or better, none `Inconclusive`.

use cedar_checking::{RecordedStep, check_step, record};
use cedar_kernel::*;

use crate::support::*;

fn call(ctx: &Ctx<'_>, function: BuiltinFunction, argument: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(function, &[argument])
}

fn constant(ctx: &Ctx<'_>, name: &str) -> Expr {
    ctx.construct(ctx.registry().function(name).unwrap(), &[])
        .unwrap()
}

/// `q·π`.
fn pi_times(ctx: &Ctx<'_>, numerator: i64, denominator: i64) -> Expr {
    ctx.multiply(fraction(ctx, numerator, denominator), constant(ctx, "pi"))
        .unwrap()
}

/// Records `build`, checks every construction step that cites a theorem,
/// and returns the theorems cited.
fn checked_steps(
    ctx: &Ctx<'_>,
    build: impl FnOnce(&Ctx<'_>) -> Result<(), Error>,
) -> Result<Vec<String>, Error> {
    let (result, recording) = record(ctx, build);
    result?;
    let mut cited = Vec::new();
    for step in recording.steps() {
        let RecordedStep::Construction(step) = step else {
            continue;
        };
        let level = check_step(ctx, &step)?;
        let names: Vec<String> = step.theorems.iter().map(|t| t.0.to_string()).collect();
        assert!(
            matches!(
                level,
                EvidenceLevel::NumericallyChecked
                    | EvidenceLevel::CedarProved
                    | EvidenceLevel::LeanCertified
            ),
            "{names:?} checked only {level:?}"
        );
        cited.extend(names);
    }
    Ok(cited)
}

fn assert_cited(cited: &[String], expected: &[&str]) {
    for name in expected {
        let full = format!("Cedar.Rules.{name}");
        assert!(cited.contains(&full), "{full} not cited: {cited:?}");
    }
}

#[test]
#[ignore = "slow: enclosure hooks cost about 0.5 ms a call in test builds"]
fn a_table_value_step_is_numerically_checked() {
    with_ctx(|ctx| {
        let cited = checked_steps(ctx, |ctx| {
            call(ctx, BuiltinFunction::Sin, pi_times(ctx, 1, 3))?;
            Ok(())
        })?;
        assert_cited(&cited, &["sinPiDivThree", "squareRootReal"]);
        Ok(())
    });
}

#[test]
#[ignore = "slow: records and checks every elementary rule with boxes"]
fn every_elementary_rule_step_is_numerically_checked() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let r = member(ctx, "r", "Reals");
        let n = member(ctx, "n", "Integers");
        let cited = checked_steps(ctx, |ctx| {
            use BuiltinFunction::{Cos, Exp, Log, Sin, Tan};
            let i = constant(ctx, "I");
            let pi = constant(ctx, "pi");
            let pi_i = |q: i64, d: i64| ctx.multiply(pi_times(ctx, q, d), i);
            let shift = |e: Expr, q: i64, d: i64| ctx.add(e, pi_times(ctx, q, d));
            let zero = int(ctx, 0);
            for function in [Exp, Sin, Cos, Tan] {
                call(ctx, function, zero)?;
            }
            call(ctx, Exp, int(ctx, 1))?;
            call(ctx, Exp, call(ctx, Log, x)?)?;
            call(ctx, Exp, ctx.add(x, pi_i(2, 1)?)?)?;
            call(ctx, Exp, ctx.add(x, pi_i(1, 1)?)?)?;
            let symbolic_turns =
                ctx.multiply(ctx.multiply(int(ctx, 2), n)?, ctx.multiply(pi, i)?)?;
            call(ctx, Exp, ctx.add(x, symbolic_turns)?)?;
            call(ctx, Exp, pi_i(1, 2)?)?;
            call(ctx, Exp, pi_i(-1, 2)?)?;
            call(ctx, Log, int(ctx, 1))?;
            call(ctx, Log, int(ctx, -1))?;
            call(ctx, Log, constant(ctx, "E"))?;
            call(ctx, Log, call(ctx, Exp, r)?)?;
            call(ctx, Log, call(ctx, Exp, ctx.add(r, pi_i(3, 2)?)?)?)?;
            for function in [Sin, Cos] {
                call(ctx, function, shift(x, 2, 1)?)?;
                call(ctx, function, shift(x, 1, 1)?)?;
                call(ctx, function, ctx.multiply(int(ctx, -1), x)?)?;
                call(ctx, function, pi_times(ctx, 5, 6))?;
                call(ctx, function, pi_times(ctx, 2, 3))?;
                for denominator in [6, 4, 3, 2] {
                    call(ctx, function, pi_times(ctx, 1, denominator))?;
                }
            }
            call(ctx, Tan, shift(x, 1, 1)?)?;
            call(ctx, Tan, ctx.multiply(int(ctx, -1), x)?)?;
            let turns = ctx.multiply(ctx.multiply(int(ctx, 2), n)?, pi)?;
            call(ctx, Sin, ctx.add(x, turns)?)?;
            for denominator in [6, 4, 3] {
                call(ctx, Tan, pi_times(ctx, 1, denominator))?;
            }
            call(ctx, Tan, pi_times(ctx, 4, 3))?;
            Ok(())
        })?;
        assert_cited(
            &cited,
            &[
                "expZero",
                "expOne",
                "expLog",
                "logDomain",
                "expPeriodic",
                "expAntiperiodic",
                "integerMultiply",
                "expHalfPi",
                "expNegativeHalfPi",
                "imaginaryUnit",
                "logOne",
                "logMinusOne",
                "logE",
                "logExpReal",
                "logExpShift",
                "realAdd",
                "sinZero",
                "cosZero",
                "tanZero",
                "sinPeriodic",
                "cosPeriodic",
                "tanPeriodic",
                "sinAntiperiodic",
                "cosAntiperiodic",
                "sinNegate",
                "cosNegate",
                "tanNegate",
                "sinSupplement",
                "cosSupplement",
                "sinPiDivSix",
                "sinPiDivFour",
                "sinPiDivThree",
                "sinPiDivTwo",
                "cosPiDivSix",
                "cosPiDivFour",
                "cosPiDivThree",
                "cosPiDivTwo",
                "tanPiDivSix",
                "tanPiDivFour",
                "tanPiDivThree",
                "squareRootReal",
            ],
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: enclosure hooks cost about 0.5 ms a call in test builds"]
fn wrong_rule_steps_are_refuted() {
    with_ctx(|ctx| {
        let step = |function: BuiltinFunction, argument, output| ConstructionStep {
            function: function.id(),
            arguments: vec![argument],
            output,
            conditions: Vec::new(),
            assumed: Vec::new(),
            theorems: vec![RuleTheorem("Cedar.Rules.keep".into())],
        };
        // sin(π/3) is not 1/2 (that is sin(π/6)).
        let table = step(
            BuiltinFunction::Sin,
            pi_times(ctx, 1, 3),
            fraction(ctx, 1, 2),
        );
        assert!(super::is_refuted(check_step(ctx, &table)));
        // log(exp z) = z only in the principal strip: wrong for complex z.
        let z = symbol(ctx, "z");
        let exp = call(ctx, BuiltinFunction::Exp, z)?;
        let unrestricted = step(BuiltinFunction::Log, exp, z);
        let result = check_step(ctx, &unrestricted);
        assert!(super::is_refuted(result.clone()), "{result:?}");
        Ok(())
    });
}
