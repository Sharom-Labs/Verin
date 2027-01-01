//! Claims whose theorem holds because its premises never do. Lean accepts
//! them, and they say nothing about a value.

use super::*;
use BuiltinFunction as B;

/// The level if Lean accepts the theorem for `claim`, and why it is not
/// `LeanCertified`.
fn raised(ctx: &Ctx<'_>, claim: Expr) -> Result<(bool, String), Error> {
    let certificate = rewrite_chain(ctx, claim, &[])?;
    let result = raised_by_acceptance(ctx, &[certificate])?;
    Ok((
        result.levels[0] == EvidenceLevel::LeanCertified,
        result.reasons[0].clone().unwrap_or_default(),
    ))
}

fn assert_withheld(ctx: &Ctx<'_>, claim: Expr) -> Result<(), Error> {
    let (certified, why) = raised(ctx, claim)?;
    assert!(!certified && why.contains("no point was found"), "{why}");
    Ok(())
}

fn assert_raised(ctx: &Ctx<'_>, claim: Expr) -> Result<(), Error> {
    let (certified, why) = raised(ctx, claim)?;
    assert!(certified, "{why}");
    Ok(())
}

/// `(L ↔ R) ∧ (L → l = r)` holds for any `l` and `r` if `L` and `R` are
/// false.
#[test]
fn two_sides_defined_nowhere_are_not_certified() {
    with_ctx(|ctx| {
        let (one, two, x) = (int(ctx, 1), int(ctx, 2), symbol(ctx, "x"));
        let at = |value| relation(ctx, B::Equal, x, int(ctx, value));
        // 1 = 2 where x is 0 and 1.
        let never = [at(0), at(1)];
        let claim = ctx.claim_call(
            B::Equal,
            &[ctx.guarded(one, &never)?, ctx.guarded(two, &never)?],
        )?;
        assert_withheld(ctx, claim)?;
        // (1 + y)/c = 1/c + y/c for a zero c that does not look it: the
        // square of 1 + x without its own expansion.
        let y = symbol(ctx, "y");
        let square = ctx.power(ctx.add(one, x)?, two)?;
        let expanded = ctx.add(ctx.add(ctx.power(x, two)?, ctx.multiply(two, x)?)?, one)?;
        let zero = ctx.add(square, ctx.multiply(int(ctx, -1), expanded)?)?;
        assert_ne!(zero, int(ctx, 0));
        for (denominator, hidden) in [(zero, true), (x, false)] {
            let inverse = ctx.power(denominator, int(ctx, -1))?;
            let claim = ctx.claim_call(
                B::Equal,
                &[
                    ctx.multiply(inverse, ctx.add(one, y)?)?,
                    ctx.add(inverse, ctx.multiply(inverse, y)?)?,
                ],
            )?;
            if hidden {
                assert_withheld(ctx, claim)?;
            } else {
                assert_raised(ctx, claim)?;
            }
        }
        Ok(())
    });
}

/// Premises that exclude each other, or a declared domain.
#[test]
fn contradictory_premises_are_not_certified() {
    with_ctx(|ctx| {
        let (one, two) = (int(ctx, 1), int(ctx, 2));
        let (x, p) = (symbol(ctx, "x"), member(ctx, "p", "PositiveReals"));
        let at = |e, value| ctx.claim_call(B::Equal, &[e, int(ctx, value)]);
        let never = ctx.claim_call(B::And, &[at(x, 0)?, at(x, 1)?])?;
        let false_equation = ctx.claim_call(B::Equal, &[one, two])?;
        for premise in [never, at(p, -1)?] {
            assert_withheld(ctx, ctx.claim_call(B::Implies, &[premise, false_equation])?)?;
        }
        // One point of the plane, which no random point meets.
        let claim = ctx.claim_call(B::Equal, &[ctx.power(x, two)?, int(ctx, 9)])?;
        assert_raised(ctx, ctx.claim_call(B::Implies, &[at(x, 3)?, claim])?)?;
        Ok(())
    });
}
