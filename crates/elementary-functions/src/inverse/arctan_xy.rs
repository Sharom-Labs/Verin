//! `arctan(x=x, y=y)`: the angle of the point `(x, y)`, `arg(x + iy)` in
//! `(-π, π]`, defined for real `x` and `y` not both zero. Keep rational
//! coordinates unless the point has a known exact angle. A positive
//! symbolic real `x` with real `y` can reduce to `arctan(y/x)`.

use std::cmp::Ordering;

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{Construction, Error, FactBits, RuleOutcome};

use crate::angles::leaf;
use crate::constants::pi;
use crate::facts::{eligible, number, real};
use crate::guards::undefined;
use crate::names::Named;
use crate::parity::negate;

pub(crate) fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let [x, y] = construction.arguments() else {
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
            "arctan(x=…, y=…) is undefined at the origin (the point has no angle)",
        ));
    }
    if let (Some(b), Some(a)) = (number(ctx, y)?, number(ctx, x)?) {
        return exact(construction, &a, &b);
    }
    // A positive x and a real y: the right half-plane, where the angle is
    // arctan(y/x). Without y real the rewrite would be defined where the
    // input is not.
    if real(&x_facts) && x_facts.bits.contains(FactBits::POSITIVE) && real(&y_facts) {
        construction.cite("Verin.Rules.arctanXYRightHalf");
        let ratio = ctx.multiply(y, ctx.power(x, ctx.integer(Integer::from_i64(-1))?)?)?;
        return Ok(RuleOutcome::Replace(Named::Arctan.call(ctx, &[ratio])?));
    }
    Ok(RuleOutcome::Keep)
}

/// The angle of `(a, b)` for exact rationals, not both zero.
fn exact(
    construction: &mut Construction<'_, '_>,
    a: &Rational,
    b: &Rational,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    if a.is_zero() {
        let half = Rational::new(Integer::ONE, Integer::from_i64(2), ctx.run())?;
        let right = ctx.multiply(leaf(ctx, &half)?, pi(ctx)?)?;
        return Ok(RuleOutcome::Replace(if b.signum() > 0 {
            construction.cite("Verin.Rules.arctanXYUp");
            right
        } else {
            construction.cite("Verin.Rules.arctanXYDown");
            negate(ctx, right)?
        }));
    }
    // Of the exactly tabulated tangent values, only 0 and ±1 are rational.
    let ratio = if b.is_zero() {
        Integer::ZERO
    } else if *a == *b {
        Integer::ONE
    } else if *a == b.negate() {
        Integer::from_i64(-1)
    } else {
        return Ok(RuleOutcome::Keep);
    };
    let angle = Named::Arctan.call(ctx, &[ctx.integer(ratio)?])?;
    let angle = match (a.signum().cmp(&0), b.signum() >= 0) {
        (Ordering::Greater, _) => {
            construction.cite("Verin.Rules.arctanXYRightHalf");
            angle
        }
        (_, true) => {
            construction.cite("Verin.Rules.arctanXYUpperLeft");
            ctx.add(angle, pi(ctx)?)?
        }
        (_, false) => {
            construction.cite("Verin.Rules.arctanXYLowerLeft");
            ctx.add(angle, negate(ctx, pi(ctx)?)?)?
        }
    };
    Ok(RuleOutcome::Replace(angle))
}
