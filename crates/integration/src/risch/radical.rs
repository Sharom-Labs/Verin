//! Exact pullback for rational differentials in one radical of a
//! transcendental coordinate. This is not an algebraic tower decision.
use super::*;
use verin_kernel::{FactBits, IdSet, Rational, SymbolOptions};

fn fractional_power(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Expr, i64, i64)>, Error> {
    if let NodeView::Call {
        function,
        arguments: &[u, e],
    } = ctx.view(e)?
        && function == B::Power.id()
        && let NodeView::Rational(q) = ctx.view(e)?
        && let (Some(m @ -64..=64), Some(n @ 2..=16)) =
            (q.numerator().to_i64(), q.denominator().to_i64())
    {
        return Ok(Some((u, m, n)));
    }
    Ok(None)
}

pub(super) fn integrate(b: &Builder<'_, '_>, e: Expr) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    let zero = b.integer(0)?;
    let mut dep = Dependence::new(b.variable);
    let mut attempted = std::collections::HashSet::new();
    let mut pending = vec![e];
    let mut visited = IdSet::default();
    while let Some(factor) = pending.pop() {
        if !visited.insert(factor) {
            continue;
        }
        let Some((u, _, n)) = fractional_power(ctx, factor)? else {
            if let NodeView::Call {
                function,
                arguments,
            } = ctx.view(factor)?
                && (function == B::Multiply.id()
                    || function == B::Add.id()
                    || function == B::Power.id())
            {
                pending.extend_from_slice(arguments);
            }
            continue;
        };
        if !dep.mentions(ctx, u)? || attempted.len() == 4 || !attempted.insert((u, n)) {
            continue;
        }
        // Rational radicands belong to the algebraic charts. Only run
        // this retry for a radicand with a collected exp or log head.
        let mut heads = vec![];
        collect(ctx, &mut dep, u, &mut heads)?;
        if heads.is_empty() {
            continue;
        }
        let Some(du) = derivative(b, u)? else {
            continue;
        };
        if du == zero {
            continue;
        }
        let quotient = b.divide(e, du)?;
        let quotient = match ctx.view(quotient)? {
            NodeView::Guarded { value, .. } => value,
            _ => quotient,
        };
        let t = ctx.fresh_symbol(21, SymbolOptions::default())?;
        let power = |m| ctx.power(t, b.integer(m)?);
        let mut substitutions = vec![(u, power(n)?)];
        let mut pending = vec![quotient];
        let mut seen = IdSet::default();
        while let Some(part) = pending.pop() {
            if !seen.insert(part) {
                continue;
            }
            if let Some((base, a, d)) = fractional_power(ctx, part)?
                && base == u
                && n % d == 0
            {
                substitutions.push((part, power(a * (n / d))?));
            } else if let NodeView::Call { arguments, .. } = ctx.view(part)? {
                pending.extend_from_slice(arguments);
            }
        }
        let transformed = verin_rewriting::substitute_exact(ctx, quotient, &substitutions)?;
        if dep.mentions(ctx, transformed)? {
            continue;
        }
        let differential = b.multiply(&[b.integer(n)?, power(n - 1)?, transformed])?;
        let (differential, conditions) = match ctx.view(differential)? {
            NodeView::Guarded { value, conditions } => (value, conditions),
            _ => (differential, &[][..]),
        };
        let at = ctx.power(
            u,
            b.rational(&Rational::new(
                Integer::ONE,
                Integer::from_i64(n),
                ctx.run(),
            )?)?,
        )?;
        let real = ctx.facts(u)?.bits.contains(FactBits::POSITIVE);
        if let Some(value) = change::rational_at(b, t, differential, at, real)? {
            let conditions = conditions
                .iter()
                .map(|&condition| verin_rewriting::substitute_exact(ctx, condition, &[(t, at)]))
                .collect::<Result<Vec<_>, _>>()?;
            return ctx.guarded(value, &conditions).map(Some);
        }
    }
    Ok(None)
}
