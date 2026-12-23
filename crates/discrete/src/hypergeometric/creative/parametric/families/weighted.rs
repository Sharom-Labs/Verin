//! Pascal's two-weight shift, with a polynomial continuation to zero weights.
//! For nonnegative n all summands and the flux are polynomials in x,y. Thus
//! the cross-multiplied identity does not lose the x=0 or y=0 specializations.

use verin_kernel::{BuiltinFunction as B, Error, NodeView};

use crate::{int, neg, sub};

use super::{Fold, Spec};

pub(super) fn read(f: &Fold<'_, '_>) -> Result<Option<Spec>, Error> {
    let ctx = f.ctx;
    let nk = sub(ctx, f.n, f.k)?;
    let mut x = None;
    let mut y = None;
    for &factor in f.factors()? {
        if let NodeView::Call {
            function,
            arguments: [base, exp],
        } = ctx.view(factor)?
            && function == B::Power.id()
            && matches!(
                ctx.view(*base)?,
                NodeView::Symbol(_) | NodeView::Integer(_) | NodeView::Rational(_)
            )
            && *base != f.n
        {
            if *exp == f.k {
                x = Some(*base)
            }
            if *exp == nk {
                y = Some(*base)
            }
        }
    }
    let (Some(x), Some(y)) = (x, y) else {
        return Ok(None);
    };
    if !ctx.facts(x)?.is_finite_scalar() || !ctx.facts(y)?.is_finite_scalar() {
        return Ok(None);
    }
    let one = int(ctx, 1)?;
    let n1 = ctx.add(f.n, one)?;
    let k1 = ctx.add(f.k, one)?;
    let u = sub(ctx, n1, f.k)?;
    let weights = ctx.multiply(ctx.power(x, f.k)?, ctx.power(y, nk)?)?;
    if ctx.multiply(f.binomial(f.n, f.k)?, weights)? != f.body {
        return Ok(None);
    }
    let base = ctx.add(x, y)?;
    let mut variables = vec![f.n, f.k];
    for w in [x, y] {
        if matches!(ctx.view(w)?, NodeView::Symbol(_)) && !variables.contains(&w) {
            variables.push(w);
        }
    }
    if variables.len() == 2 {
        return Ok(None);
    }
    // Leading coefficient 1, S(0)=1. The flux has the factor k at the
    // lower endpoint and the shifted binomial vanishes above n+1.
    Ok(Some(Spec {
        variables,
        u,
        v: ctx.multiply(n1, y)?,
        a: ctx.multiply(u, x)?,
        b: ctx.multiply(k1, y)?,
        lower: f.k,
        recurrence: [neg(ctx, base)?, one],
        value: ctx.power(base, f.n)?,
    }))
}
