//! Extract common rational power content before a surrounding quotient
//! has to treat each fractional power as an unrelated atom.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FactBits, Integer, NodeView, Rational};

fn arguments<'w>(ctx: &Ctx<'w>, e: Expr, head: B) -> Result<Option<&'w [Expr]>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == head.id() => Some(arguments),
        _ => None,
    })
}

fn factors<'a>(ctx: &'a Ctx<'_>, e: &'a Expr) -> Result<&'a [Expr], Error> {
    Ok(arguments(ctx, *e, B::Multiply)?.unwrap_or(std::slice::from_ref(e)))
}

fn exponent(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) if n.bit_length() <= 8 => Some(Rational::from_integer(n.clone())),
        NodeView::Rational(q)
            if q.numerator().bit_length().max(q.denominator().bit_length()) <= 8 =>
        {
            Some(q.clone())
        }
        _ => None,
    })
}

fn trial(ctx: &Ctx<'_>, terms: &[&[Expr]], base: Expr) -> Result<Option<Expr>, Error> {
    let facts = ctx.facts(base)?;
    if !facts.is_finite_scalar() || !facts.bits.contains(FactBits::POSITIVE) {
        return Ok(None);
    }
    let mut rows = Vec::with_capacity(terms.len());
    for &term in terms {
        let mut one = None;
        for (i, &factor) in term.iter().enumerate() {
            let q = if factor == base {
                Some(Rational::ONE)
            } else if let Some([b, p]) = arguments(ctx, factor, B::Power)?
                && *b == base
            {
                exponent(ctx, *p)?
            } else {
                // Distributivity here is for finite scalar coefficients,
                // not the indeterminate arithmetic of extended values.
                if !ctx.facts(factor)?.is_finite_scalar() {
                    return Ok(None);
                }
                continue;
            };
            let Some(q) = q.filter(|q| q.signum() > 0) else {
                return Ok(None);
            };
            if one.replace((i, q)).is_some() {
                return Ok(None);
            }
        }
        let Some(row) = one else { return Ok(None) };
        rows.push(row);
    }
    let Some((_, minimum)) = rows.iter().min_by(|a, b| a.1.cmp(&b.1)) else {
        return Ok(None);
    };
    if rows.iter().all(|(_, q)| q == minimum) {
        return Ok(None);
    }
    let mut reduced = Vec::with_capacity(terms.len());
    for (&term, (i, q)) in terms.iter().zip(&rows) {
        let delta = q.subtract(minimum, ctx.run())?;
        let mut rest = term.to_vec();
        if delta.signum() == 0 {
            rest.remove(*i);
        } else {
            rest[*i] = ctx.power(base, ctx.rational(delta)?)?;
        }
        reduced.push(if rest.is_empty() {
            ctx.integer(Integer::ONE)?
        } else {
            ctx.construct_builtin(B::Multiply, &rest)?
        });
    }
    let content = ctx.power(base, ctx.rational(minimum.clone())?)?;
    ctx.multiply(content, ctx.construct_builtin(B::Add, &reduced)?)
        .map(Some)
}

/// Each term still carries all its other factors. The power law applies
/// to finite positive bases, so subtracting the common exponent introduces
/// no pole and does not cross a principal branch.
pub(super) fn candidate(ctx: &Ctx<'_>, input: Expr) -> Result<Option<Expr>, Error> {
    let Some(terms) = arguments(ctx, input, B::Add)?.filter(|terms| (2..=8).contains(&terms.len()))
    else {
        return Ok(None);
    };
    let terms = terms
        .iter()
        .map(|e| factors(ctx, e))
        .collect::<Result<Vec<_>, _>>()?;
    from_factors(ctx, &terms)
}

pub(super) fn from_factors(ctx: &Ctx<'_>, terms: &[&[Expr]]) -> Result<Option<Expr>, Error> {
    if !(2..=8).contains(&terms.len()) {
        return Ok(None);
    }
    let mut seen = Vec::new();
    for &term in terms {
        if term.len() > 8 {
            return Ok(None);
        }
        for &factor in term {
            let Some([base, e]) = arguments(ctx, factor, B::Power)? else {
                continue;
            };
            if !matches!(ctx.view(*e)?, NodeView::Rational(q) if q.signum() > 0)
                || seen.contains(base)
            {
                continue;
            }
            seen.push(*base);
            if let Some(output) = trial(ctx, terms, *base)? {
                return Ok(Some(output));
            }
        }
    }
    Ok(None)
}
