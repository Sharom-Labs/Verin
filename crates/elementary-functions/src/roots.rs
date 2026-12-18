//! `sqrt(t)` is `t^(1/2)` (Mathlib's principal power), so it never exists
//! as a node of its own: the core power rules decide everything about it.

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{Construction, Error, RuleOutcome};

pub(crate) fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let [radicand] = construction.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let half = Rational::new(Integer::ONE, Integer::from_i64(2), ctx.run())?;
    Ok(RuleOutcome::Replace(
        ctx.power(*radicand, ctx.rational(half)?)?,
    ))
}
