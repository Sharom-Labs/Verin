//! `terms` (proposed name): collect the terms of a sum that share a
//! factor, `a·x + b·x + c` to `(a + b)·x + c`. A ring identity, so it
//! needs no condition and cites no theorem (Lean proves it by `ring`).

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, FactBits, NodeView};

use super::Tools;
use crate::rewrite::{Rewrite, factor_slice, is_number, product, sum};

pub(crate) fn collect(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    _root: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let NodeView::Call {
        function,
        arguments: list,
    } = ctx.view(node)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Add.id() {
        return Ok(None);
    }
    let split;
    let pair;
    let split = if let [a, b] = list {
        pair = [factor_slice(ctx, a)?, factor_slice(ctx, b)?];
        &pair[..]
    } else {
        split = list
            .iter()
            .map(|t| factor_slice(ctx, t))
            .collect::<Result<Vec<_>, _>>()?;
        &split[..]
    };
    let shared = if let [a, b] = split {
        shared_pair(ctx, a, b)?
    } else {
        shared_factor(tools, split)?
    };
    let Some(shared) = shared else {
        if !tools.exploring
            && let Some(output) = verin_checking::checkers::positive_power_content(ctx, split)?
        {
            return tools.best(node, vec![Rewrite::new(output, &[])]);
        }
        return Ok(None);
    };
    let Some(side) = side(ctx, split, shared)? else {
        return Ok(None);
    };
    let mut inside = Vec::new();
    let mut outside = Vec::new();
    for (index, parts) in split.iter().enumerate() {
        let at = match side {
            Side::Left => parts.iter().position(|&f| f == shared),
            Side::Right => parts.iter().rposition(|&f| f == shared),
        };
        match at {
            Some(at) => {
                let mut rest = parts.to_vec();
                rest.remove(at);
                inside.push(product(ctx, &rest)?);
            }
            None => outside.push(list[index]),
        }
    }
    let inside = sum(ctx, &inside)?;
    outside.push(match side {
        Side::Left => ctx.multiply(shared, inside)?,
        Side::Right => ctx.multiply(inside, shared)?,
    });
    let output = sum(ctx, &outside)?;
    tools.best(node, vec![Rewrite::new(output, &[])])
}

/// The side of the collected sum that the shared factor stands on.
#[derive(Clone, Copy)]
enum Side {
    Left,
    Right,
}

/// Where `shared` can be written so that no product changes its order:
/// anywhere for a scalar, otherwise only on the side where it stands in
/// every term that has it. `None` when there is no such side, or when a
/// scalar would be added to a matrix (`B·A + A` is not `(B + 1)·A`).
fn side(ctx: &Ctx<'_>, split: &[&[Expr]], shared: Expr) -> Result<Option<Side>, Error> {
    if is_scalar(ctx, shared)? {
        return Ok(Some(Side::Right));
    }
    let (mut left, mut right) = (true, true);
    let mut shaped = None;
    for parts in split {
        let (Some(first), Some(last)) = (
            parts.iter().position(|&f| f == shared),
            parts.iter().rposition(|&f| f == shared),
        ) else {
            continue;
        };
        right &= last + 1 == parts.len();
        for &factor in &parts[..first] {
            left &= is_scalar(ctx, factor)?;
        }
        let mut matrix = false;
        for (index, &factor) in parts.iter().enumerate() {
            matrix |= index != last && ctx.facts(factor)?.domain.shape.is_some();
        }
        if *shaped.get_or_insert(matrix) != matrix {
            return Ok(None);
        }
    }
    Ok(if right {
        Some(Side::Right)
    } else if left {
        Some(Side::Left)
    } else {
        None
    })
}

fn is_scalar(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(ctx.facts(e)?.bits.contains(FactBits::SCALAR))
}

// Two terms keep their direct scan: no incidence counts or size lookups.
fn shared_pair(ctx: &Ctx<'_>, a: &[Expr], b: &[Expr]) -> Result<Option<Expr>, Error> {
    for &factor in a {
        if b.contains(&factor) && !is_number(ctx, factor)? {
            return Ok(Some(factor));
        }
    }
    Ok(None)
}

/// Collect a factor shared by the most terms. At equal incidence, remove
/// the larger duplicate before collecting coefficients that could conceal it.
#[inline(never)]
fn shared_factor(tools: &mut Tools<'_, '_>, split: &[&[Expr]]) -> Result<Option<Expr>, Error> {
    let ctx = tools.ctx;
    let mut best: Option<(usize, Expr)> = None;
    let mut seen = Vec::new();
    for &parts in split {
        for &factor in parts {
            if seen.contains(&factor) || is_number(ctx, factor)? {
                continue;
            }
            seen.push(factor);
            let count = split.iter().filter(|p| p.contains(&factor)).count();
            if count < 2 {
                continue;
            }
            let prefer = match best {
                None => true,
                Some((c, _)) if count != c => count > c,
                Some((_, old)) => tools.size(factor)? > tools.size(old)?,
            };
            if prefer {
                best = Some((count, factor));
            }
        }
    }
    Ok(best.map(|(_, factor)| factor))
}
