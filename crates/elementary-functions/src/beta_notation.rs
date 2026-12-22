//! Exact beta specializations within the positive-shape chart.

use verin_kernel::{Construction, Error, FactBits, Integer, NodeView, Rational, RuleOutcome};

pub(super) fn complete(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let &[a, b] = c.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let one = Integer::ONE;
    for (a, b) in [(a, b), (b, a)] {
        let b_facts = ctx.facts(b)?;
        if matches!(ctx.view(a)?, NodeView::Integer(n) if *n == one)
            && b_facts.is_finite_scalar()
            && b_facts.bits.contains(FactBits::POSITIVE)
        {
            return Ok(RuleOutcome::Replace(
                ctx.power(b, ctx.integer(Integer::from_i64(-1))?)?,
            ));
        }
    }
    let (NodeView::Integer(a), NodeView::Integer(b)) = (ctx.view(a)?, ctx.view(b)?) else {
        return Ok(RuleOutcome::Keep);
    };
    let (Some(a), Some(b)) = (
        a.to_i64().filter(|n| (1..=128).contains(n)),
        b.to_i64().filter(|n| (1..=128).contains(n)),
    ) else {
        return Ok(RuleOutcome::Keep);
    };
    // B(a,b) = 1/((a+b−1) choose(a+b−2, min(a,b)−1)).
    let (k, m) = (a.min(b), a.max(b));
    let mut p = Integer::from_i64(a + b - 1);
    let mut q = Integer::ONE;
    for j in 1..k {
        ctx.check()?;
        p = p.multiply(&Integer::from_i64(m + j - 1), ctx.run())?;
        q = q.multiply(&Integer::from_i64(j), ctx.run())?;
    }
    Ok(RuleOutcome::Replace(ctx.rational(Rational::new(
        q,
        p,
        ctx.run(),
    )?)?))
}

fn endpoint(c: &mut Construction<'_, '_>, regularized: bool) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let &[x, a, b] = c.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    for shape in [a, b] {
        let facts = ctx.facts(shape)?;
        if !facts.is_finite_scalar() || !facts.bits.contains(FactBits::POSITIVE) {
            return Ok(RuleOutcome::Keep);
        }
    }
    let NodeView::Integer(x) = ctx.view(x)? else {
        return Ok(RuleOutcome::Keep);
    };
    if x.is_zero() {
        return Ok(RuleOutcome::Replace(ctx.integer(Integer::ZERO)?));
    }
    if *x != Integer::ONE {
        return Ok(RuleOutcome::Keep);
    }
    if regularized {
        return Ok(RuleOutcome::Replace(ctx.integer(Integer::ONE)?));
    }
    let beta = ctx
        .registry()
        .function("beta_function")
        .expect("registered complete beta");
    Ok(RuleOutcome::Replace(ctx.construct(beta, &[a, b])?))
}

pub(super) fn incomplete(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    endpoint(c, false)
}
pub(super) fn regularized(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    endpoint(c, true)
}
