//! Give rationally scaled square roots common coordinates. Positive real
//! scaling commutes with the principal square root even for complex bases.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, IdMap, Integer, NodeView, Rational};

use super::Scan;

/// Only the value-reading tree is rebuilt. Its poles need not have the same
/// spelling: the caller keeps the nonzero conditions of the original tree.
pub(super) fn normalize(ctx: &Ctx<'_>, input: Expr, scan: &Scan) -> Result<Option<Expr>, Error> {
    if scan.roots.len() < 2 {
        return Ok(None);
    }
    let half = ctx.rational(Rational::new(
        Integer::ONE,
        Integer::from_i64(2),
        ctx.run(),
    )?)?;
    let mut replacements = IdMap::default();
    // Postorder: a radicand may already contain one of the earlier roots.
    for &(root, base) in &scan.roots {
        if matches!(
            ctx.view(base)?,
            NodeView::Integer(_) | NodeView::Rational(_)
        ) {
            continue;
        }
        let base = rebuild(ctx, base, &replacements, &mut IdMap::default())?;
        let (content, primitive) = split(ctx, base)?;
        let reduced = ctx.power(primitive, half)?;
        let result = if content == Rational::ONE {
            reduced
        } else {
            ctx.multiply(ctx.power(ctx.rational(content)?, half)?, reduced)?
        };
        if result != root {
            replacements.insert(root, result);
        }
    }
    if replacements.is_empty() {
        return Ok(None);
    }
    let value = rebuild(ctx, input, &replacements, &mut IdMap::default())?;
    Ok((value != input).then_some(value))
}

fn rebuild(
    ctx: &Ctx<'_>,
    e: Expr,
    replacements: &IdMap<Expr, Expr>,
    memo: &mut IdMap<Expr, Expr>,
) -> Result<Expr, Error> {
    if let Some(&output) = replacements.get(&e).or_else(|| memo.get(&e)) {
        return Ok(output);
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(e);
    };
    let args = arguments
        .iter()
        .map(|&arg| rebuild(ctx, arg, replacements, memo))
        .collect::<Result<Vec<_>, _>>()?;
    let output = if args == arguments {
        e
    } else {
        ctx.construct(function, &args)?
    };
    memo.insert(e, output);
    Ok(output)
}

fn number(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
        NodeView::Rational(q) => Some(q.clone()),
        _ => None,
    })
}

fn coefficient(ctx: &Ctx<'_>, term: Expr) -> Result<(Rational, Vec<Expr>), Error> {
    if let Some(q) = number(ctx, term)? {
        return Ok((q, Vec::new()));
    }
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(term)?
        && function == B::Multiply.id()
    {
        let mut q = Rational::ONE;
        let mut factors = Vec::with_capacity(arguments.len());
        for &factor in arguments {
            if let Some(c) = number(ctx, factor)? {
                q = q.multiply(&c, ctx.run())?;
            } else {
                factors.push(factor);
            }
        }
        return Ok((q, factors));
    }
    Ok((Rational::ONE, vec![term]))
}

fn split(ctx: &Ctx<'_>, base: Expr) -> Result<(Rational, Expr), Error> {
    let run = ctx.run();
    let summands = match ctx.view(base)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() => arguments,
        _ => std::slice::from_ref(&base),
    };
    let terms = summands
        .iter()
        .map(|&t| coefficient(ctx, t))
        .collect::<Result<Vec<_>, _>>()?;
    let mut numerator = Integer::ZERO;
    let mut denominator = Integer::ONE;
    for (q, _) in &terms {
        if q.is_zero() {
            continue;
        }
        numerator = numerator.gcd(&q.numerator().abs(), run)?;
        let gcd = denominator.gcd(q.denominator(), run)?;
        denominator = denominator
            .divide_floor(&gcd, run)?
            .0
            .multiply(q.denominator(), run)?;
    }
    if numerator.is_zero() || (numerator == Integer::ONE && denominator == Integer::ONE) {
        return Ok((Rational::ONE, base));
    }
    let content = Rational::new(numerator, denominator, run)?;
    let primitive = terms
        .into_iter()
        .map(|(q, mut factors)| {
            let q = q.divide(&content, run)?;
            if q != Rational::ONE || factors.is_empty() {
                factors.push(ctx.rational(q)?);
            }
            match factors.as_slice() {
                [only] => Ok(*only),
                _ => ctx.construct_builtin(B::Multiply, &factors),
            }
        })
        .collect::<Result<Vec<_>, Error>>()?;
    let primitive = match primitive.as_slice() {
        [only] => *only,
        _ => ctx.construct_builtin(B::Add, &primitive)?,
    };
    Ok((content, primitive))
}
