//! `arctan2(y, x)`: the angle of the point `(x, y)`, `arg(x + iy)` in
//! `(-π, π]`, defined for real `y` and `x` not both zero. Exact rationals
//! reduce to `arctan(y/x)` by quadrant, and so does a positive real `x`
//! with a real `y`.

use std::cmp::Ordering;

use cedar_arithmetic::{Integer, Rational};
use cedar_kernel::{Construction, Error, Expr, FactBits, RuleOutcome};

use crate::angles::leaf;
use crate::constants::pi;
use crate::facts::{eligible, number, real};
use crate::guards::undefined;
use crate::names::Named;
use crate::parity::negate;

pub(crate) fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let [y, x] = construction.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let (y, x) = (*y, *x);
    let (y_facts, x_facts) = (ctx.facts(y)?, ctx.facts(x)?);
    if !eligible(&y_facts) || !eligible(&x_facts) {
        return Ok(RuleOutcome::Keep);
    }
    if y_facts.bits.contains(FactBits::ZERO) && x_facts.bits.contains(FactBits::ZERO) {
        return Err(undefined(
            None,
            "arctan2 is undefined at the origin (the point has no angle)",
        ));
    }
    if let (Some(b), Some(a)) = (number(ctx, y)?, number(ctx, x)?) {
        return exact(construction, &b, &a).map(RuleOutcome::Replace);
    }
    // A positive x and a real y: the right half-plane, where the angle is
    // arctan(y/x). Without y real the rewrite would be defined where the
    // input is not.
    if real(&x_facts) && x_facts.bits.contains(FactBits::POSITIVE) && real(&y_facts) {
        construction.cite("Cedar.Rules.arctan2RightHalf");
        let ratio = ctx.multiply(y, ctx.power(x, ctx.integer(Integer::from_i64(-1))?)?)?;
        return Ok(RuleOutcome::Replace(Named::Arctan.call(ctx, &[ratio])?));
    }
    Ok(RuleOutcome::Keep)
}

/// The angle of `(a, b)` for exact rationals, not both zero.
fn exact(
    construction: &mut Construction<'_, '_>,
    b: &Rational,
    a: &Rational,
) -> Result<Expr, Error> {
    let ctx = construction.ctx();
    if a.is_zero() {
        let half = Rational::new(Integer::ONE, Integer::from_i64(2), ctx.run())?;
        let right = ctx.multiply(leaf(ctx, &half)?, pi(ctx)?)?;
        return Ok(if b.signum() > 0 {
            construction.cite("Cedar.Rules.arctan2Up");
            right
        } else {
            construction.cite("Cedar.Rules.arctan2Down");
            negate(ctx, right)?
        });
    }
    let ratio = b.divide(a, ctx.run())?;
    let angle = Named::Arctan.call(ctx, &[leaf(ctx, &ratio)?])?;
    match (a.signum().cmp(&0), b.signum() >= 0) {
        (Ordering::Greater, _) => {
            construction.cite("Cedar.Rules.arctan2RightHalf");
            Ok(angle)
        }
        (_, true) => {
            construction.cite("Cedar.Rules.arctan2UpperLeft");
            ctx.add(angle, pi(ctx)?)
        }
        (_, false) => {
            construction.cite("Cedar.Rules.arctan2LowerLeft");
            ctx.add(angle, negate(ctx, pi(ctx)?)?)
        }
    }
}
