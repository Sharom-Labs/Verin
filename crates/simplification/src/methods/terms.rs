//! `terms` (proposed name): collect the terms of a sum that share a
//! factor, `a·x + b·x + c` to `(a + b)·x + c`. A ring identity, so it
//! needs no condition and cites no theorem (Lean proves it by `ring`).

use verin_kernel::{BuiltinFunction, Error, Expr, NodeView};

use super::Tools;
use crate::rewrite::{Rewrite, factor_slice, is_number, product, sum, terms};

pub(crate) fn collect(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    _root: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let NodeView::Call { function, .. } = ctx.view(node)? else {
        return Ok(None);
    };
    if function != BuiltinFunction::Add.id() {
        return Ok(None);
    }
    let list = terms(ctx, node)?;
    let split: Vec<&[Expr]> = list
        .iter()
        .map(|t| factor_slice(ctx, t))
        .collect::<Result<_, _>>()?;
    // The non-numeric factor shared by the most terms (first seen on ties).
    let mut best: Option<(usize, Expr)> = None;
    let mut seen = Vec::new();
    for &parts in &split {
        for &factor in parts {
            if seen.contains(&factor) || is_number(ctx, factor)? {
                continue;
            }
            seen.push(factor);
            let count = split.iter().filter(|p| p.contains(&factor)).count();
            if count >= 2 && best.is_none_or(|(c, _)| count > c) {
                best = Some((count, factor));
            }
        }
    }
    let Some((_, shared)) = best else {
        return Ok(None);
    };
    let mut inside = Vec::new();
    let mut outside = Vec::new();
    for (index, parts) in split.iter().enumerate() {
        match parts.iter().position(|&f| f == shared) {
            Some(at) => {
                let mut rest = parts.to_vec();
                rest.remove(at);
                inside.push(product(ctx, &rest)?);
            }
            None => outside.push(list[index]),
        }
    }
    outside.push(ctx.multiply(sum(ctx, &inside)?, shared)?);
    let output = sum(ctx, &outside)?;
    tools.best(node, vec![Rewrite::new(output, &[])])
}
