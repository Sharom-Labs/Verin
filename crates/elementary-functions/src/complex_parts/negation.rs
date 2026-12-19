//! A canonical sign for sums, so that `abs(y - x)` and `abs(x - y)` are one
//! node (and `sign(y - x)` is `-sign(x - y)`). The leading term is the one
//! whose factors other than its rational coefficient come first in the
//! kernel's canonical order; negation keeps those factors, so `s` and `-s`
//! lead with the same term, with opposite signs, and exactly one of them
//! leads with a positive coefficient when negation only changes the
//! coefficients. Construction can also rewrite terms (including
//! algebraic factors), so verify that the proposed orientation is stable.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, NodeView};

use crate::facts::number;

/// A term as (its rational coefficient's sign, the other factors): the
/// factors are what negation leaves unchanged.
fn split<'w>(ctx: &Ctx<'w>, term: &'w Expr) -> Result<(bool, Vec<Expr>), Error> {
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(*term)?
        && function == BuiltinFunction::Multiply.id()
    {
        let mut negative = false;
        let mut rest = Vec::with_capacity(arguments.len());
        for &factor in arguments {
            match number(ctx, factor)? {
                Some(value) => negative = value.signum() < 0,
                None => rest.push(factor),
            }
        }
        return Ok((negative, rest));
    }
    Ok((false, vec![*term]))
}

/// The sign of the coefficient of the term whose other factors come first
/// in the kernel's canonical order (numbers are skipped): the same term in
/// `s` and `-s`, with opposite signs. `None` for a sum of numbers.
fn leads_negative(ctx: &Ctx<'_>, terms: &[Expr]) -> Result<Option<bool>, Error> {
    let mut best: Option<(bool, Vec<Expr>)> = None;
    for term in terms {
        if number(ctx, *term)?.is_some() {
            continue;
        }
        let candidate = split(ctx, term)?;
        let better = match &best {
            None => true,
            Some((_, factors)) => {
                let order = candidate
                    .1
                    .iter()
                    .zip(factors)
                    .map(|(a, b)| ctx.compare(*a, *b))
                    .find(|order| order.is_ne())
                    .unwrap_or_else(|| candidate.1.len().cmp(&factors.len()));
                order.is_lt()
            }
        };
        if better {
            best = Some(candidate);
        }
    }
    Ok(best.map(|(negative, _)| negative))
}

/// `-e` when `e` is a sum whose leading term (see [`leads_negative`]) is
/// negative; otherwise `None`.
pub(crate) fn negated_sum(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Expr>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Add.id() || leads_negative(ctx, arguments)? != Some(true) {
        return Ok(None);
    }
    let minus_one = ctx.integer(Integer::from_i64(-1))?;
    let mut terms = Vec::with_capacity(arguments.len());
    for &term in arguments {
        terms.push(ctx.multiply(minus_one, term)?);
    }
    let candidate = ctx.construct_builtin(BuiltinFunction::Add, &terms)?;
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(candidate)?
        && function == BuiltinFunction::Add.id()
        && leads_negative(ctx, arguments)? == Some(true)
    {
        return Ok(None);
    }
    Ok(Some(candidate))
}
