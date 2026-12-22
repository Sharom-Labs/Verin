//! Exact normalization of the integral heads.
use crate::facts;
use verin_kernel::{Construction, Error, FactBits, Integer, RuleOutcome};

pub(super) fn zero(
    c: &mut Construction<'_, '_>,
    theorem: &'static str,
) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let f = ctx.facts(c.arguments()[0])?;
    if !facts::eligible(&f) || !f.bits.contains(FactBits::ZERO) {
        return Ok(RuleOutcome::Keep);
    }
    let value = ctx.integer(Integer::ZERO)?;
    c.cite(theorem);
    Ok(RuleOutcome::Replace(value))
}
