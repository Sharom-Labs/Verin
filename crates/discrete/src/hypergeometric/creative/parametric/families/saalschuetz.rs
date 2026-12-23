//! Saalschütz in pole-free Gamma notation: h=c-a-b. The two (-1)^k
//! factors from the terminating and balancing rising products cancel.

use verin_kernel::{Error, Expr, FactBits, FunctionId, StandardDomain};

use crate::{div, int, neg, sub};

use super::{Fold, Spec, same_product};

pub(super) fn read(f: &Fold<'_, '_>) -> Result<Option<Spec>, Error> {
    let ctx = f.ctx;
    let Some(gamma) = ctx.registry().function("gamma") else {
        return Ok(None);
    };
    let parameters = f.symbols()?;
    let [a, b, h] = parameters.as_slice() else {
        return Ok(None);
    };
    for &p in &parameters {
        let facts = ctx.facts(p)?;
        if !facts.domain.standard.contains(StandardDomain::REALS)
            || !facts.bits.contains(FactBits::POSITIVE)
        {
            return Ok(None);
        }
    }
    for (a, b, h) in [(*a, *b, *h), (*a, *h, *b), (*b, *h, *a)] {
        if let Some(spec) = candidate(f, gamma, a, b, h)? {
            return Ok(Some(spec));
        }
    }
    Ok(None)
}

fn candidate(
    f: &Fold<'_, '_>,
    gamma: FunctionId,
    a: Expr,
    b: Expr,
    h: Expr,
) -> Result<Option<Spec>, Error> {
    let ctx = f.ctx;
    let c = ctx.add(ctx.add(a, b)?, h)?;
    let ak = ctx.add(a, f.k)?;
    let bk = ctx.add(b, f.k)?;
    let ck = ctx.add(c, f.k)?;
    let hn = ctx.add(h, f.n)?;
    let hnk = sub(ctx, hn, f.k)?;
    let gamma_product = |args: &[Expr]| {
        args.iter().try_fold(int(ctx, 1)?, |p, &x| {
            ctx.multiply(p, ctx.construct(gamma, &[x])?)
        })
    };
    let term = div(
        ctx,
        ctx.multiply(f.binomial(f.n, f.k)?, gamma_product(&[ak, bk, hnk, c])?)?,
        gamma_product(&[a, b, hn, ck])?,
    )?;
    let variables = vec![f.n, f.k, a, b, h];
    if !same_product(ctx, &variables, term, f.body)? {
        return Ok(None);
    }
    let one = int(ctx, 1)?;
    let n1 = ctx.add(f.n, one)?;
    let cn = ctx.add(c, f.n)?;
    let ah = ctx.add(a, h)?;
    let bh = ctx.add(b, h)?;
    let ahn = ctx.add(ah, f.n)?;
    let bhn = ctx.add(bh, f.n)?;
    let n1k = sub(ctx, n1, f.k)?;
    // Gamma arguments are positive throughout the support. Leading
    // (c+n)(h+n) never vanishes; one summand gives S(0)=1.
    let value = div(
        ctx,
        gamma_product(&[ahn, bhn, c, h])?,
        gamma_product(&[ah, bh, cn, hn])?,
    )?;
    Ok(Some(Spec {
        variables,
        u: ctx.multiply(n1k, hn)?,
        v: ctx.multiply(n1, hnk)?,
        a: ctx.multiply(ctx.multiply(n1k, ak)?, bk)?,
        b: ctx.multiply(ctx.multiply(ctx.add(f.k, one)?, ck)?, hnk)?,
        lower: ctx.multiply(f.k, sub(ctx, ck, one)?)?,
        recurrence: [neg(ctx, ctx.multiply(ahn, bhn)?)?, ctx.multiply(cn, hn)?],
        value,
    }))
}
