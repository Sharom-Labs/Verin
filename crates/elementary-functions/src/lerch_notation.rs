//! Exact endpoint values of the principal Lerch chart.

use verin_kernel::{Construction, Ctx, Error, Expr, FactBits, Integer, NodeView, RuleOutcome};

fn real_part_above(ctx: &Ctx<'_>, x: Expr, threshold: i64) -> Result<bool, Error> {
    let f = ctx.facts(x)?;
    if !f.is_finite_scalar() {
        return Ok(false);
    }
    if threshold == 0 && f.bits.contains(FactBits::POSITIVE) {
        return Ok(true);
    }
    let Some(re) = ctx.registry().function("real_part") else {
        return Ok(false);
    };
    let part = ctx.construct(re, &[x])?;
    let diff = ctx.add(part, ctx.integer(Integer::from_i64(-threshold))?)?;
    let f = ctx.facts(diff)?;
    Ok(f.is_finite_scalar() && f.bits.contains(FactBits::POSITIVE))
}

pub(super) fn construct(step: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let &[z, s, a] = step.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let ctx = step.ctx();
    let NodeView::Integer(point) = ctx.view(z)? else {
        return Ok(RuleOutcome::Keep);
    };
    let at_zero = point.is_zero();
    let at_one = *point == Integer::ONE;
    if (!at_zero && !at_one) || !real_part_above(ctx, a, 0)? {
        return Ok(RuleOutcome::Keep);
    }
    if at_zero && ctx.facts(s)?.is_finite_scalar() {
        let minus = ctx.integer(Integer::from_i64(-1))?;
        return Ok(RuleOutcome::Replace(ctx.power(a, ctx.multiply(minus, s)?)?));
    }
    if at_one && real_part_above(ctx, s, 1)? {
        let Some(zeta) = ctx.registry().function("zeta_function") else {
            return Ok(RuleOutcome::Keep);
        };
        return Ok(RuleOutcome::Replace(ctx.construct(zeta, &[s, a])?));
    }
    Ok(RuleOutcome::Keep)
}
