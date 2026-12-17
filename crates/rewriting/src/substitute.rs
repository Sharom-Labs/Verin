//! Rebuilding an expression with its placeholders replaced.

use std::collections::HashMap;

use cedar_kernel::{Ctx, Error, Expr, FactBits, NodeView};

use crate::functions::Functions;

/// Replaces every placeholder node `p` in `e` by `replace(p)` (or leaves it
/// when that is `None`), rebuilding through construction bottom up. Only
/// parts that contain a placeholder are visited.
pub(crate) fn replace_placeholders(
    ctx: &Ctx<'_>,
    functions: Functions,
    e: Expr,
    replace: &mut dyn FnMut(Expr) -> Result<Option<Expr>, Error>,
) -> Result<Expr, Error> {
    let mut memo = HashMap::new();
    walk(ctx, functions, e, replace, &mut memo)
}

fn walk(
    ctx: &Ctx<'_>,
    functions: Functions,
    e: Expr,
    replace: &mut dyn FnMut(Expr) -> Result<Option<Expr>, Error>,
    memo: &mut HashMap<Expr, Expr>,
) -> Result<Expr, Error> {
    if !ctx.facts(e)?.bits.contains(FactBits::HAS_PATTERN_VARIABLE) {
        return Ok(e);
    }
    if let Some(&done) = memo.get(&e) {
        return Ok(done);
    }
    let result = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } => {
            if function == functions.pattern_variable {
                replace(e)?.unwrap_or(e)
            } else {
                let mut changed = false;
                let mut new = Vec::with_capacity(arguments.len());
                for &argument in arguments {
                    let value = walk(ctx, functions, argument, replace, memo)?;
                    changed |= value != argument;
                    new.push(value);
                }
                if changed {
                    ctx.construct(function, &new)?
                } else {
                    e
                }
            }
        }
        NodeView::Apply { head, arguments } => {
            let new_head = walk(ctx, functions, head, replace, memo)?;
            let mut new = Vec::with_capacity(arguments.len());
            for &argument in arguments {
                new.push(walk(ctx, functions, argument, replace, memo)?);
            }
            ctx.apply(new_head, &new)?
        }
        NodeView::Guarded { value, conditions } => {
            let value = walk(ctx, functions, value, replace, memo)?;
            let mut new = Vec::with_capacity(conditions.len());
            for &condition in conditions {
                new.push(walk(ctx, functions, condition, replace, memo)?);
            }
            ctx.guarded(value, &new)?
        }
        NodeView::Lambda { arity, body } => {
            let body = walk(ctx, functions, body, replace, memo)?;
            ctx.lambda(arity, body)?
        }
        _ => e,
    };
    memo.insert(e, result);
    Ok(result)
}

/// Every placeholder node in `e`, in first-occurrence order of a preorder
/// walk (arguments in their stored order).
pub(crate) fn placeholders(
    ctx: &Ctx<'_>,
    functions: Functions,
    e: Expr,
) -> Result<Vec<Expr>, Error> {
    let mut found = Vec::new();
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if !ctx.facts(e)?.bits.contains(FactBits::HAS_PATTERN_VARIABLE) {
            continue;
        }
        let children: &[Expr] = match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => {
                if function == functions.pattern_variable {
                    if !found.contains(&e) {
                        found.push(e);
                    }
                    continue;
                }
                arguments
            }
            NodeView::Apply { head, arguments } => {
                stack.extend(arguments.iter().rev());
                stack.push(head);
                continue;
            }
            NodeView::Guarded { value, conditions } => {
                stack.extend(conditions.iter().rev());
                stack.push(value);
                continue;
            }
            NodeView::Lambda { body, .. } => {
                stack.push(body);
                continue;
            }
            _ => continue,
        };
        stack.extend(children.iter().rev());
    }
    Ok(found)
}
