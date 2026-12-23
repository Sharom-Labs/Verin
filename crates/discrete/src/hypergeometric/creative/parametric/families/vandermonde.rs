//! Vandermonde with independent n,m,r. A factorial quotient cannot be
//! evaluated across negative factorials. Accept an explicit zero extension,
//! or retain the exact domain n <= r <= m of the unguarded quotient on 0..n.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView, Truth};

use crate::{int, neg, sub, truth};

use super::{Fold, Spec, natural, same_product};

pub(super) fn read(f: &Fold<'_, '_>) -> Result<Option<Spec>, Error> {
    let parameters = f.symbols()?;
    let [a, b] = parameters.as_slice() else {
        return Ok(None);
    };
    if !natural(f.ctx, *a)? || !natural(f.ctx, *b)? {
        return Ok(None);
    }
    if let Some(spec) = candidate(f, *a, *b)? {
        return Ok(Some(spec));
    }
    candidate(f, *b, *a)
}

fn candidate(f: &Fold<'_, '_>, m: Expr, r: Expr) -> Result<Option<Spec>, Error> {
    let ctx = f.ctx;
    let zero = int(ctx, 0)?;
    let one = int(ctx, 1)?;
    let yes = ctx.construct_builtin(B::True, &[])?;
    let le = |a, b| ctx.construct_builtin(B::LessOrEqual, &[a, b]);
    let rk = sub(ctx, r, f.k)?;
    let term = ctx.multiply(f.binomial(f.n, f.k)?, f.binomial(m, rk)?)?;
    let variables = vec![f.n, f.k, m, r];
    let explicit = if let NodeView::Call {
        function,
        arguments: [branch, test, fallback, end],
    } = ctx.view(f.body)?
        && function == B::Piecewise.id()
    {
        if *fallback != zero
            || *end != yes
            || !support(ctx, *test, zero, rk, m)?
            || !same_product(ctx, &variables, term, *branch)?
        {
            return Ok(None);
        }
        true
    } else if same_product(ctx, &variables, term, f.body)? {
        false
    } else {
        return Ok(None);
    };
    let total = ctx.add(f.n, m)?;
    let total1 = ctx.add(total, one)?;
    let value = f.binomial(total, r)?;
    // For r<=m the initial value is C(m,r) at n=0. For r>m the
    // first nonempty support is at n=r-m: the sole endpoint term is
    // one. Before that both sides vanish. The leading coefficient has
    // one zero there (at n=r-m-1), which is never used for induction.
    let value = if explicit {
        ctx.construct_builtin(B::Piecewise, &[value, le(r, total)?, zero, yes])?
    } else {
        let mut guards = Vec::new();
        for condition in [le(f.n, r)?, le(r, m)?] {
            match truth(ctx, condition)? {
                Truth::True => {}
                Truth::False => return Ok(None),
                _ => guards.push(condition),
            }
        }
        ctx.guarded(value, &guards)?
    };
    let n1 = ctx.add(f.n, one)?;
    let u = sub(ctx, n1, f.k)?;
    let mrk = sub(ctx, m, rk)?;
    Ok(Some(Spec {
        variables,
        u,
        v: n1,
        a: ctx.multiply(u, rk)?,
        b: ctx.multiply(ctx.add(f.k, one)?, ctx.add(mrk, one)?)?,
        lower: ctx.multiply(f.k, mrk)?,
        recurrence: [neg(ctx, total1)?, sub(ctx, total1, r)?],
        value,
    }))
}

fn support(ctx: &Ctx<'_>, test: Expr, zero: Expr, rk: Expr, m: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [p, q],
    } = ctx.view(test)?
    else {
        return Ok(false);
    };
    if function != B::And.id() {
        return Ok(false);
    }
    let is_le = |test, a, b| {
        Ok::<_, Error>(match ctx.view(test)? {
            NodeView::Call {
                function,
                arguments: [x, y],
            } => {
                (function == B::LessOrEqual.id() && (*x, *y) == (a, b))
                    || (function == B::GreaterOrEqual.id() && (*x, *y) == (b, a))
            }
            _ => false,
        })
    };
    Ok((is_le(*p, zero, rk)? && is_le(*q, rk, m)?) || (is_le(*q, zero, rk)? && is_le(*p, rk, m)?))
}
