//! A polynomial times a geometric progression on a right-infinite range.
//! The Newton basis at the lower endpoint makes each geometric moment
//! r^j/(1-r)^(j+1), with absolute convergence certified by |r| < 1.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, IdMap, NodeView, Truth};

use super::{binder, div, geometric, int, polynomial, rational, sub, truth};

pub(super) fn sum(
    ctx: &Ctx<'_>,
    lambda: Expr,
    a: Expr,
    problem: Expr,
) -> Result<Option<Expr>, Error> {
    let NodeView::Integer(start) = ctx.view(a)? else {
        return Ok(None);
    };
    let Some(start) = start.to_i64().filter(|n| n.unsigned_abs() <= 4096) else {
        return Ok(None);
    };
    let NodeView::Lambda { arity: 1, body } = ctx.view(lambda)? else {
        return Ok(None);
    };
    let factors = match ctx.view(body)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Multiply.id() => arguments,
        _ => std::slice::from_ref(&body),
    };
    let one = int(ctx, 1)?;
    let zero = int(ctx, 0)?;
    let mut poly = one;
    let mut degree = 0;
    let mut ratio = geometric::one();
    let mut scalar = geometric::one();
    let mut symbolic = None;
    let mut memo = IdMap::default();
    for &factor in factors {
        if let Some(d) = polynomial::degree(ctx, factor, &mut memo)? {
            degree += d;
            if degree > polynomial::MAX_DEGREE {
                return Ok(None);
            }
            poly = ctx.multiply(poly, factor)?;
        } else if let Some(g) = geometric::term(ctx, factor, 0)? {
            ratio = ratio.multiply(&g.ratio, ctx.run())?;
            scalar = scalar.multiply(&g.coefficient, ctx.run())?;
        } else if symbolic.is_none()
            && let NodeView::Call {
                function,
                arguments: [base, exponent],
            } = ctx.view(factor)?
            && function == B::Power.id()
            && matches!(ctx.view(*base)?, NodeView::Symbol(_))
            && ctx.facts(*base)?.is_finite_scalar()
            && matches!(ctx.view(*exponent)?, NodeView::Slot(0))
        {
            symbolic = Some(*base);
        } else {
            return Ok(None);
        }
    }
    // Constant literal geometric sums have a simpler existing rule.
    if degree == 0 && symbolic.is_none() {
        return Ok(None);
    }
    let ratio = ctx.rational(ratio)?;
    let r = match symbolic {
        Some(base) => ctx.multiply(ratio, base)?,
        None => ratio,
    };
    let poly = ctx.lambda(1, poly)?;
    let mut samples = (0..=i64::from(degree))
        .map(|j| binder::instantiate(ctx, poly, &[int(ctx, start + j)?]))
        .collect::<Result<Vec<_>, _>>()?;
    let mut differences = Vec::with_capacity(samples.len());
    while !samples.is_empty() {
        ctx.check()?;
        differences.push(samples[0]);
        for j in 0..samples.len() - 1 {
            samples[j] = sub(ctx, samples[j + 1], samples[j])?;
        }
        samples.pop();
    }
    while differences.last() == Some(&zero) {
        differences.pop();
    }
    if differences.is_empty() && symbolic.is_none() {
        return Ok(Some(zero));
    }
    let mut guards = Vec::new();
    if let Some(q) = rational(ctx, r)? {
        let magnitude = q.abs().subtract(&geometric::one(), ctx.run())?.signum();
        if magnitude >= 0 {
            let last = *differences.last().expect("nonzero polynomial");
            let Some(lead) = rational(ctx, last)? else {
                return Ok(None);
            };
            let pos = ctx.construct_builtin(B::Infinity, &[])?;
            let neg = ctx.construct_builtin(B::NegativeInfinity, &[])?;
            if q.signum() > 0 {
                return Ok(Some(if lead.signum() == scalar.signum() {
                    pos
                } else {
                    neg
                }));
            }
            if magnitude == 0 && differences.len() == 1 {
                let first = lead
                    .multiply(&scalar, ctx.run())?
                    .multiply(&q.power(start, ctx.run())?, ctx.run())?;
                let sign = first.signum();
                let first = ctx.rational(first)?;
                let (low, high) = if sign < 0 {
                    (first, zero)
                } else {
                    (zero, first)
                };
                return geometric::oscillation(ctx, problem, low, high).map(Some);
            }
            // For r != 1 the partial sums are a constant plus r^N times a
            // polynomial of the same degree: the leading multiplier is
            // r/(r-1). At r < 0 the unbounded subsequences have opposite signs.
            return geometric::oscillation(ctx, problem, neg, pos).map(Some);
        }
    } else {
        let contract =
            ctx.construct_builtin(B::Less, &[ctx.construct_builtin(B::Magnitude, &[r])?, one])?;
        if truth(ctx, contract)? == Truth::False {
            return Ok(None);
        }
        guards.push(contract);
        // At start = 0 the first term is p(0)·r^0 = p(0), also for r = 0.
        if start < 0 {
            guards.push(ctx.construct_builtin(B::NotEqual, &[r, zero])?);
        }
    }
    let denom = sub(ctx, one, r)?;
    let mut answer = zero;
    // Horner evaluation in r/(1-r), with a final scale r^start/(1-r).
    let x = div(ctx, r, denom)?;
    for d in differences.into_iter().rev() {
        answer = ctx.add(d, ctx.multiply(x, answer)?)?;
    }
    let at_start = if start == 0 { one } else { ctx.power(r, a)? };
    let scale = div(ctx, ctx.multiply(ctx.rational(scalar)?, at_start)?, denom)?;
    ctx.guarded(ctx.multiply(scale, answer)?, &guards).map(Some)
}
