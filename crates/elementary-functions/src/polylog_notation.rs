//! Exact values on the principal polylogarithm branch.

use verin_kernel::{
    BuiltinFunction as B, Construction, Error, FactBits, Integer, NodeView, RuleOutcome,
};

pub(super) fn construct(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let &[z, s] = c.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let int = |n| ctx.integer(Integer::from_i64(n));
    let minus = int(-1)?;
    if matches!(ctx.view(z)?, NodeView::Integer(n) if n.is_zero()) {
        return Ok(RuleOutcome::Replace(int(0)?));
    }
    if matches!(ctx.view(z)?, NodeView::Integer(n) if *n == Integer::ONE)
        && ctx
            .facts(ctx.add(s, minus)?)?
            .bits
            .contains(FactBits::POSITIVE)
    {
        let zeta = ctx
            .registry()
            .function("zeta_function")
            .expect("registered zeta");
        return Ok(RuleOutcome::Replace(ctx.construct(zeta, &[s])?));
    }
    let NodeView::Integer(n) = ctx.view(s)? else {
        return Ok(RuleOutcome::Keep);
    };
    let Some(n) = n.to_i64().filter(|&n| (-16..=1).contains(&n)) else {
        return Ok(RuleOutcome::Keep);
    };
    let d = ctx.add(int(1)?, ctx.multiply(minus, z)?)?;
    if !ctx.facts(d)?.bits.contains(FactBits::POSITIVE) {
        return Ok(RuleOutcome::Keep);
    }
    if n == 1 {
        return Ok(RuleOutcome::Replace(
            ctx.multiply(minus, ctx.construct_builtin(B::Log, &[d])?)?,
        ));
    }
    // At z = -∞ the rational function would be the undefined `∞·0`.
    if !ctx.facts(d)?.is_finite_scalar() {
        return Ok(RuleOutcome::Keep);
    }
    // Eulerian numbers: A(r,k) = (k+1) A(r-1,k) + (r-k) A(r-1,k-1).
    // For n = 0 the numerator is just z.
    let r = -n;
    let mut row = vec![1_i64];
    for j in 2..=r {
        ctx.check()?;
        row = (0..j)
            .map(|k| {
                let at = |k| row.get(k as usize).copied().unwrap_or(0);
                (k + 1) * at(k) + (j - k) * at(k - 1)
            })
            .collect();
    }
    let mut p = int(0)?;
    for a in row.into_iter().rev() {
        p = ctx.add(int(a)?, ctx.multiply(z, p)?)?;
    }
    p = ctx.multiply(z, p)?;
    Ok(RuleOutcome::Replace(
        ctx.multiply(p, ctx.power(d, int(-r - 1)?)?)?,
    ))
}
