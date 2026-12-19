//! `logs`: `c·log(a) + c·log(b)` to `c·log(a·b)` when every argument but
//! one is a positive real (Mathlib's `log (r * x) = log r + log x` for
//! `r > 0`; for complex arguments the sum of principal arguments may leave
//! `(-π, π]`), and `exp(c·log(x))` to `x^c`, the definition of the
//! principal power, guarded by `x ≠ 0` unless the facts prove it.

use verin_kernel::{BuiltinFunction, Error, Expr, NodeView};

use super::Tools;
use crate::rewrite::{
    Rewrite, argument_of, factor_slice, integer, product, relation, sign, sum, terms,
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
        combine(tools, node, arguments)
    } else if function == BuiltinFunction::Exp.id() {
        exp_of_log(tools, node)
    } else {
        Ok(None)
    }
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
        return Ok(None);
    }
    let rewrite = Rewrite::new(sum(ctx, &out)?, &["Verin.Rules.simplifyLogAddPositive"])
        .with_conditions(conditions);
    tools.best(node, vec![rewrite])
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
