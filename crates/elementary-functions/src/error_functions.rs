//! The entire error-function family. Calls stay in their own form so
//! complementary evaluation need not subtract rounded values in Python.
use verin_kernel::{
    Construction, Ctx, Error, Expr, FactBits, Facts, FunctionId, Integer, RuleOutcome,
    StandardDomain,
};

use crate::facts;

pub(super) fn zero_rule(
    c: &mut Construction<'_, '_>,
    complement: bool,
) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let f = ctx.facts(c.arguments()[0])?;
    if !facts::eligible(&f) || !f.bits.contains(FactBits::ZERO) {
        return Ok(RuleOutcome::Keep);
    }
    let value = ctx.integer(if complement {
        Integer::ONE
    } else {
        Integer::ZERO
    })?;
    Ok(RuleOutcome::Replace(value))
}

pub(super) fn infer(ctx: &Ctx<'_>, _: FunctionId, args: &[Expr]) -> Facts {
    let Ok(f) = ctx.facts(args[0]) else {
        return Facts::default();
    };
    let markers = f.bits.0 & facts::MARKERS;
    if !facts::eligible(&f) {
        return Facts {
            bits: FactBits(markers),
            ..Default::default()
        };
    }
    facts::with_bits(
        if facts::real(&f) {
            StandardDomain::REALS
        } else {
            0
        },
        markers,
    )
}
