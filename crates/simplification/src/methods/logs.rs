//! `logs`: `c·log(a) + c·log(b)` to `c·log(a·b)` when every argument but
//! one is a positive real (Mathlib's `log (r * x) = log r + log x` for
//! `r > 0`; for complex arguments the sum of principal arguments may leave
//! `(-π, π]`), and `exp(c·log(x))` to `x^c`, the definition of the
//! principal power, guarded by `x ≠ 0` unless the facts prove it.

use verin_kernel::{BuiltinFunction, Error, Expr, NodeView};

use super::Tools;
use crate::rewrite::{
    Rewrite, argument_of, factor_slice, half, integer, power_parts, product, relation, sign, sum,
    terms,
};

pub(crate) fn logs(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    _root: bool,
) -> Result<Option<Rewrite>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = tools.ctx.view(node)?
    else {
        return Ok(None);
    };
    if function == BuiltinFunction::Add.id() {
        if let [a, b] = *arguments
            && let Some(rewrite) = inverse_cosine(tools, node, a, b)?
        {
            return Ok(Some(rewrite));
        }
        combine(tools, node, arguments)
    } else if function == BuiltinFunction::Exp.id() {
        exp_of_log(tools, node)
    } else {
        Ok(None)
    }
}

/// Contract a scaled principal arccosine definition, even when the
/// radicand was expanded and the `i*z` term was split across the sum.
/// The square root must be principal, and the inner logarithm is never
/// applied to zero: `(t + sqrt(1+t²)) * (sqrt(1+t²) - t) = 1`.
fn inverse_cosine(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    a: Expr,
    b: Expr,
) -> Result<Option<Rewrite>, Error> {
    use BuiltinFunction as B;

    let ctx = tools.ctx;
    let Some(pi) = ctx.registry().function("pi") else {
        return Ok(None);
    };
    let pi_coefficient = |term: Expr| -> Result<Option<Expr>, Error> {
        let factors = factor_slice(ctx, &term)?;
        for (i, &factor) in factors.iter().enumerate() {
            if matches!(ctx.view(factor)?, NodeView::Call { function, arguments: [] } if function == pi)
            {
                return Ok(match factors {
                    [_] => Some(integer(ctx, 1)?),
                    [a, b] => {
                        let c = if i == 0 { *b } else { *a };
                        matches!(ctx.view(c)?, NodeView::Integer(_) | NodeView::Rational(_))
                            .then_some(c)
                    }
                    _ => None,
                });
            }
        }
        Ok(None)
    };
    let (c, log) = if let Some(c) = pi_coefficient(a)? {
        (c, b)
    } else if let Some(c) = pi_coefficient(b)? {
        (c, a)
    } else {
        return Ok(None);
    };
    let Some((coefficient, argument)) = log_term(tools, log)? else {
        return Ok(None);
    };
    let (Some(arccos), true) = (
        ctx.registry().function("arccos"),
        ctx.facts(argument)?.is_finite_scalar(),
    ) else {
        return Ok(None);
    };
    let one = integer(ctx, 1)?;
    let two = integer(ctx, 2)?;
    let half = half(ctx)?;
    let i = ctx.power(integer(ctx, -1)?, half)?;
    let scale = ctx.multiply(two, c)?;
    if coefficient != ctx.multiply(scale, i)? {
        return Ok(None);
    }
    let Some(parts) = crate::rewrite::arguments_of(ctx, argument, B::Add.id())? else {
        return Ok(None);
    };
    if parts.len() > 4 {
        return Ok(None);
    }
    for (n, &part) in parts.iter().enumerate() {
        let (radicand, exponent) = power_parts(ctx, part)?;
        if exponent != Some(half) {
            continue;
        }
        let rest: Vec<_> = parts
            .iter()
            .enumerate()
            .filter_map(|(j, &e)| (j != n).then_some(e))
            .collect();
        let t = sum(ctx, &rest)?;
        let expected = ctx.add(one, ctx.power(t, two)?)?;
        if !verin_checking::exact_simplification(ctx, radicand, expected)? {
            continue;
        }
        let minus_i = ctx.multiply(integer(ctx, -1)?, i)?;
        let z = sum(
            ctx,
            &rest
                .iter()
                .map(|&e| ctx.multiply(minus_i, e))
                .collect::<Result<Vec<_>, _>>()?,
        )?;
        let out = ctx.multiply(scale, ctx.construct(arccos, &[z])?)?;
        return tools.best(
            node,
            vec![Rewrite::new(out, &["Verin.Rules.arccosFromLog"])],
        );
    }
    Ok(None)
}

/// `(coefficient, argument)` when `term` is `c·log(a)` (`c` the product of
/// the other factors, 1 when there are none).
fn log_term(tools: &Tools<'_, '_>, term: Expr) -> Result<Option<(Expr, Expr)>, Error> {
    let ctx = tools.ctx;
    let parts = factor_slice(ctx, &term)?;
    for (i, &factor) in parts.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        if let Some(a) = argument_of(ctx, factor, BuiltinFunction::Log.id())? {
            let coefficient = match parts {
                [_] => integer(ctx, 1)?,
                [x, y] => {
                    if i == 0 {
                        *y
                    } else {
                        *x
                    }
                }
                _ => {
                    let mut rest = parts.to_vec();
                    rest.remove(i);
                    product(ctx, &rest)?
                }
            };
            return Ok(Some((coefficient, a)));
        }
    }
    Ok(None)
}

fn combine(tools: &mut Tools<'_, '_>, node: Expr, list: &[Expr]) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let many;
    let pair;
    let read = if let [a, b] = list {
        pair = [log_term(tools, *a)?, log_term(tools, *b)?];
        &pair[..]
    } else {
        many = list
            .iter()
            .map(|&term| log_term(tools, term))
            .collect::<Result<Vec<_>, _>>()?;
        &many[..]
    };
    if read.iter().flatten().take(2).count() < 2 {
        return Ok(None);
    }
    let mut used = vec![false; list.len()];
    let mut out = Vec::new();
    let mut conditions = Vec::new();
    let mut changed = false;
    for i in 0..list.len() {
        super::checkpoint(ctx, i)?;
        if used[i] {
            continue;
        }
        let Some((c, a)) = read[i] else {
            out.push(list[i]);
            continue;
        };
        // Every other log with the same coefficient; at most one argument
        // not known positive.
        let mut arguments = vec![a];
        let mut unknown = usize::from(!sign(ctx, a)?.positive);
        for j in i + 1..list.len() {
            super::checkpoint(ctx, j - i - 1)?;
            if used[j] {
                continue;
            }
            if let Some((d, b)) = read[j]
                && d == c
            {
                let positive = sign(ctx, b)?.positive;
                if !positive && unknown == 1 {
                    continue;
                }
                unknown += usize::from(!positive);
                used[j] = true;
                arguments.push(b);
            }
        }
        if arguments.len() >= 2 {
            changed = true;
            for &argument in &arguments {
                if sign(ctx, argument)?.positive {
                    conditions.push(relation(
                        ctx,
                        BuiltinFunction::Greater,
                        argument,
                        integer(ctx, 0)?,
                    )?);
                }
            }
            let log = ctx.construct_builtin(BuiltinFunction::Log, &[product(ctx, &arguments)?])?;
            out.push(ctx.multiply(c, log)?);
        } else {
            out.push(list[i]);
        }
    }
    if !changed {
        return differences(tools, node, list, read);
    }
    let rewrite = Rewrite::new(sum(ctx, &out)?, &["Verin.Rules.simplifyLogAddPositive"])
        .with_conditions(conditions);
    tools.best(node, vec![rewrite])
}

/// A positive real divisor scales a complex argument without changing its
/// principal argument. Match opposite signed coefficients in any order;
/// a nonpositive or unknown divisor cannot be moved through the logarithm.
fn differences(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    list: &[Expr],
    logs: &[Option<(Expr, Expr)>],
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let mut candidates = Vec::new();
    let minus = integer(ctx, -1)?;
    for (i, entry) in logs.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        let Some((coefficient, divisor)) = *entry else {
            continue;
        };
        if !sign(ctx, divisor)?.positive
            || !ctx.facts(divisor)?.is_finite_scalar()
            || !ctx.facts(coefficient)?.is_finite_scalar()
        {
            continue;
        }
        let opposite = ctx.multiply(minus, coefficient)?;
        for (j, entry) in logs.iter().enumerate() {
            super::checkpoint(ctx, j)?;
            let Some((c, numerator)) = *entry else {
                continue;
            };
            if i == j || opposite != c || !ctx.facts(numerator)?.is_finite_scalar() {
                continue;
            }
            let quotient = ctx.multiply(numerator, ctx.power(divisor, minus)?)?;
            let log = ctx.construct_builtin(BuiltinFunction::Log, &[quotient])?;
            let mut out = list.to_vec();
            out[j] = ctx.multiply(c, log)?;
            out.remove(i);
            let condition = relation(ctx, BuiltinFunction::Greater, divisor, integer(ctx, 0)?)?;
            candidates.push(
                Rewrite::new(sum(ctx, &out)?, &["Verin.Rules.simplifyLogSubPositive"])
                    .with_conditions(vec![condition]),
            );
        }
    }
    tools.best(node, candidates)
}

/// `exp(Σ cᵢ·log(xᵢ) + r)` to `Π xᵢ^cᵢ · exp(r)`, each `xᵢ ≠ 0` kept as a
/// guard where the facts do not prove it (the input is undefined there).
fn exp_of_log(tools: &mut Tools<'_, '_>, node: Expr) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let Some(argument) = argument_of(ctx, node, BuiltinFunction::Exp.id())? else {
        return Ok(None);
    };
    let mut powers = Vec::new();
    let mut rest = Vec::new();
    let mut guards = Vec::new();
    for (i, term) in terms(ctx, argument)?.into_iter().enumerate() {
        super::checkpoint(ctx, i)?;
        match log_term(tools, term)? {
            Some((c, x)) => {
                if !sign(ctx, x)?.nonzero {
                    guards.push(relation(
                        ctx,
                        BuiltinFunction::NotEqual,
                        x,
                        integer(ctx, 0)?,
                    )?);
                }
                powers.push(ctx.power(x, c)?);
            }
            None => rest.push(term),
        }
    }
    if powers.is_empty() {
        return Ok(None);
    }
    if !rest.is_empty() {
        powers.push(ctx.construct_builtin(BuiltinFunction::Exp, &[sum(ctx, &rest)?])?);
    }
    let mut output = product(ctx, &powers)?;
    if !guards.is_empty() {
        output = ctx.guarded(output, &guards)?;
    }
    tools.best(
        node,
        vec![Rewrite::new(output, &["Verin.Rules.simplifyExpLog"])],
    )
}
