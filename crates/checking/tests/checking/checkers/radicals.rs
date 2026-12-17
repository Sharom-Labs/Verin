//! Canonical radicals: every recorded construction step is checked (exactly
//! or with boxes), and wrong canonical forms are refuted.

use cedar_checking::{RecordedStep, check_step, record};
use cedar_kernel::*;

use super::{is_refuted, power_step};
use crate::support::*;

/// Records `build`, checks every construction step, and returns the cited theorems.
fn checked_citations(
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
        assert!(
            matches!(
                level,
                EvidenceLevel::NumericallyChecked | EvidenceLevel::CedarProved
            ),
            "{level:?}"
        );
        cited.extend(step.theorems.iter().map(|t| t.0.to_string()));
    }
    Ok(cited)
}

#[test]
fn canonical_radical_steps_are_checked() {
    with_ctx(|ctx| {
        let cited = checked_citations(ctx, |ctx| {
            for (base, top, bottom) in [(12, 1, 2), (4, 1, 4), (2, 3, 2), (2, -1, 3), (12, 1, 3)] {
                ctx.power(int(ctx, base), fraction(ctx, top, bottom))?;
            }
            ctx.power(fraction(ctx, 2, 3), fraction(ctx, 1, 2))?;
            Ok(())
        })?;
        for name in [
            "Cedar.Rules.positiveProductPower",
            "Cedar.Rules.positiveIntegerPart",
            "Cedar.Rules.positiveInversePower",
            "Cedar.Rules.positiveTower",
        ] {
            assert!(cited.iter().any(|c| c == name), "{name} not cited");
        }
        Ok(())
    });
}

#[test]
fn radical_product_steps_are_checked() {
    with_ctx(|ctx| {
        let cited = checked_citations(ctx, |ctx| {
            let root_two = ctx.power(int(ctx, 2), fraction(ctx, 1, 2))?;
            let root_six = ctx.power(int(ctx, 6), fraction(ctx, 1, 2))?;
            ctx.multiply(root_two, root_six)?;
            let product =
                ctx.multiply(int(ctx, 2), ctx.power(int(ctx, 3), fraction(ctx, 1, 2))?)?;
            ctx.power(product, fraction(ctx, 1, 2))?;
            Ok(())
        })?;
        for name in [
            "Cedar.Rules.positiveProductPower",
            "Cedar.Rules.mergePowers",
        ] {
            assert!(cited.iter().any(|c| c == name), "{name} not cited");
        }
        Ok(())
    });
}

#[test]
fn wrong_canonical_radicals_are_refuted() {
    with_ctx(|ctx| {
        // The square goes with the root it belongs to: √12 is 2√3, not 3√2.
        let root_two = ctx.power(int(ctx, 2), fraction(ctx, 1, 2))?;
        let wrong = power_step(
            vec![int(ctx, 12), fraction(ctx, 1, 2)],
            ctx.multiply(int(ctx, 3), root_two)?,
            Vec::new(),
        );
        assert!(is_refuted(check_step(ctx, &wrong)));
        // A rescaled base keeps the positive root: 4^(1/4) = √2, not -√2.
        let negated = power_step(
            vec![int(ctx, 4), fraction(ctx, 1, 4)],
            ctx.multiply(int(ctx, -1), root_two)?,
            Vec::new(),
        );
        assert!(is_refuted(check_step(ctx, &negated)));
        Ok(())
    });
}

#[test]
#[ignore = "slow: seeded sweep of checked radical products"]
fn seeded_radical_products_are_checked() {
    with_ctx(|ctx| {
        let mut state: u64 = 0x7ad1_ca15;
        let mut next = |bound: i64| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            (state >> 33) as i64 % bound
        };
        let mut items = Vec::new();
        for _ in 0..48 {
            let bottom = [2, 3, 4, 6][next(4) as usize];
            let first = (2 + next(60), next(2 * bottom) - bottom + 1, bottom);
            let second = (2 + next(60), next(2 * bottom) - bottom + 1, bottom);
            items.push((first, second));
        }
        checked_citations(ctx, |ctx| {
            for ((a, p, q), (b, r, s)) in items {
                let left = ctx.power(int(ctx, a), fraction(ctx, p, q))?;
                let right = ctx.power(int(ctx, b), fraction(ctx, r, s))?;
                ctx.multiply(left, right)?;
            }
            Ok(())
        })?;
        Ok(())
    });
}
