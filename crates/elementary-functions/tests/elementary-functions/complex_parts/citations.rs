//! Every complex-component rule cites theorems of the Lean library, and
//! the checker (exact Gaussian points, then the enclosures) confirms every
//! recorded step at `numerically_checked` or better.

use cedar_checking::{RecordedStep, check_step, record, theorems::is_known_theorem};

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
    for e in [p, n, root, negate(ctx, root), ctx.multiply(p, x)?] {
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
                    EvidenceLevel::NumericallyChecked | EvidenceLevel::CedarProved
                ),
                "step {:?} only {level:?}",
                step.theorems
            );
        }
        for expected in [
            "Cedar.Rules.absNonnegative",
            "Cedar.Rules.absNonpositive",
            "Cedar.Rules.absGaussian",
            "Cedar.Rules.absMultiply",
            "Cedar.Rules.absRealPower",
            "Cedar.Rules.absExp",
            "Cedar.Rules.absConjugate",
            "Cedar.Rules.absSignNonzero",
            "Cedar.Rules.absNegate",
            "Cedar.Rules.conjugateReal",
            "Cedar.Rules.conjugateGaussian",
            "Cedar.Rules.conjugateAdd",
            "Cedar.Rules.conjugateMultiply",
            "Cedar.Rules.conjugateIntegerPower",
            "Cedar.Rules.conjugateMinusOnePower",
            "Cedar.Rules.conjugateExp",
            "Cedar.Rules.conjugateSin",
            "Cedar.Rules.conjugateCos",
            "Cedar.Rules.conjugateTan",
            "Cedar.Rules.conjugateInvolutive",
            "Cedar.Rules.realPartReal",
            "Cedar.Rules.realPartGaussian",
            "Cedar.Rules.realPartAdd",
            "Cedar.Rules.realPartRealFactor",
            "Cedar.Rules.realPartImaginaryFactor",
            "Cedar.Rules.realPartConjugate",
            "Cedar.Rules.imaginaryPartReal",
            "Cedar.Rules.imaginaryPartGaussian",
            "Cedar.Rules.imaginaryPartAdd",
            "Cedar.Rules.imaginaryPartRealFactor",
            "Cedar.Rules.imaginaryPartImaginaryFactor",
            "Cedar.Rules.imaginaryPartConjugate",
            "Cedar.Rules.signPositive",
            "Cedar.Rules.signNegative",
            "Cedar.Rules.signZero",
            "Cedar.Rules.signGaussian",
            "Cedar.Rules.signMultiply",
            "Cedar.Rules.signMinusOnePower",
            "Cedar.Rules.signIdempotent",
            "Cedar.Rules.signNegate",
            "Cedar.Rules.phasePositive",
            "Cedar.Rules.phaseNegative",
            "Cedar.Rules.phaseMinusOnePower",
            "Cedar.Rules.phaseNegatedMinusOnePower",
            "Cedar.Rules.phasePositiveFactor",
        ] {
            assert!(
                cited.iter().any(|name| name == expected),
                "{expected} not cited"
            );
        }
        Ok(())
    })
}

#[test]
fn every_cited_theorem_is_known() {
    with_ctx(|ctx| {
        let (result, recording) = record(ctx, constructions);
        result?;
        for step in recording.steps() {
            if let RecordedStep::Construction(step) = step {
                for theorem in &step.theorems {
                    assert!(
                        is_known_theorem(&theorem.0),
                        "unknown theorem {}",
                        theorem.0
                    );
                }
            }
        }
        Ok(())
    })
}
