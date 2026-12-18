//! Every complex-component rule cites theorems of the Lean library, and
//! the checker (exact Gaussian points, then the enclosures) confirms every
//! recorded step at `numerically_checked` or better.

use verin_checking::{RecordedStep, check_step, record};
use verin_format::theorems::is_known_theorem;

use super::*;

fn constructions(ctx: &Ctx<'_>) -> Result<(), Error> {
    let x = symbol(ctx, "x");
    let y = symbol(ctx, "y");
    let r = member(ctx, "r", "Reals");
    let p = member(ctx, "p", "PositiveReals");
    let n = member(ctx, "n", "NegativeReals");
    let i = i(ctx);
    let sum = ctx.add(x, ctx.multiply(i, y)?)?;
    let difference = ctx.add(y, negate(ctx, x))?;
    let exponential = call(ctx, BuiltinFunction::Exp, x)?;
    let root = ctx.power(int(ctx, -1), fraction(ctx, 1, 3))?;
    for e in [
        p,
        n,
        gaussian(ctx, 3, 4),
        ctx.multiply(int(ctx, -2), ctx.multiply(x, y)?)?,
        ctx.power(x, fraction(ctx, 1, 2))?,
        exponential,
        conjugate(ctx, x),
        difference,
    ] {
        apply(ctx, "abs", e)?;
    }
    apply(ctx, "abs", sign(ctx, exponential))?;
    for e in [
        r,
        gaussian(ctx, 1, -2),
        sum,
        ctx.power(x, int(ctx, 3))?,
        root,
        exponential,
        call(ctx, BuiltinFunction::Sin, x)?,
        call(ctx, BuiltinFunction::Cos, x)?,
        call(ctx, BuiltinFunction::Tan, x)?,
        conjugate(ctx, x),
    ] {
        apply(ctx, "conjugate", e)?;
    }
    let scaled = ctx.multiply(ctx.multiply(p, i)?, x)?;
    for name in ["real_part", "imaginary_part"] {
        for e in [
            r,
            gaussian(ctx, 2, 5),
            sum,
            scaled,
            ctx.multiply(r, x)?,
            conjugate(ctx, x),
        ] {
            apply(ctx, name, e)?;
        }
    }
    for e in [
        p,
        n,
        int(ctx, 0),
        gaussian(ctx, 3, 4),
        ctx.multiply(int(ctx, 2), x)?,
        root,
        sign(ctx, x),
        difference,
    ] {
        apply(ctx, "sign", e)?;
    }
    for e in [
        p,
        n,
        root,
        negate(ctx, root),
        ctx.multiply(p, x)?,
        gaussian(ctx, -3, 4),
    ] {
        apply(ctx, "phase", e)?;
    }
    Ok(())
}

#[test]
#[ignore = "slow: checks every recorded step with enclosures"]
fn rules_cite_known_theorems_and_check() {
    with_ctx(|ctx| {
        let (result, recording) = record(ctx, constructions);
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
            let level = check_step(ctx, &step)?;
            assert!(
                matches!(
                    level,
                    EvidenceLevel::NumericallyChecked | EvidenceLevel::VerinProved
                ),
                "step {:?} only {level:?}",
                step.theorems
            );
        }
        for expected in [
            "Verin.Rules.absNonnegative",
            "Verin.Rules.absNonpositive",
            "Verin.Rules.absGaussian",
            "Verin.Rules.absMultiply",
            "Verin.Rules.absRealPower",
            "Verin.Rules.absExp",
            "Verin.Rules.absConjugate",
            "Verin.Rules.absSignNonzero",
            "Verin.Rules.absNegate",
            "Verin.Rules.conjugateReal",
            "Verin.Rules.conjugateGaussian",
            "Verin.Rules.conjugateAdd",
            "Verin.Rules.conjugateMultiply",
            "Verin.Rules.conjugateIntegerPower",
            "Verin.Rules.conjugateMinusOnePower",
            "Verin.Rules.conjugateExp",
            "Verin.Rules.conjugateSin",
            "Verin.Rules.conjugateCos",
            "Verin.Rules.conjugateTan",
            "Verin.Rules.conjugateInvolutive",
            "Verin.Rules.realPartReal",
            "Verin.Rules.realPartGaussian",
            "Verin.Rules.realPartAdd",
            "Verin.Rules.realPartRealFactor",
            "Verin.Rules.realPartImaginaryFactor",
            "Verin.Rules.realPartConjugate",
            "Verin.Rules.imaginaryPartReal",
            "Verin.Rules.imaginaryPartGaussian",
            "Verin.Rules.imaginaryPartAdd",
            "Verin.Rules.imaginaryPartRealFactor",
            "Verin.Rules.imaginaryPartImaginaryFactor",
            "Verin.Rules.imaginaryPartConjugate",
            "Verin.Rules.signPositive",
            "Verin.Rules.signNegative",
            "Verin.Rules.signZero",
            "Verin.Rules.signGaussian",
            "Verin.Rules.signMultiply",
            "Verin.Rules.signMinusOnePower",
            "Verin.Rules.signIdempotent",
            "Verin.Rules.signNegate",
            "Verin.Rules.phasePositive",
            "Verin.Rules.phaseNegative",
            "Verin.Rules.phaseMinusOnePower",
            "Verin.Rules.phaseNegatedMinusOnePower",
            "Verin.Rules.phasePositiveFactor",
            "Verin.Rules.phaseGaussian",
        ] {
            assert!(
                cited.iter().any(|name| name == expected),
                "{expected} not cited"
            );
        }
        Ok(())
    })
}
