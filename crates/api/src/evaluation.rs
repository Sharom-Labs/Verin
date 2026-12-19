//! Explicit evaluation observes pending operations or retries stopped calls,
//! then releases holds.
//! Ordinary observation never releases holds.

use std::collections::HashMap;
use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, FactBits, NodeView, Value};

use crate::{CallOutcome, evaluate_incomplete, run_intrinsic};

/// The shared evaluation body, also used by sessions that support resuming.
#[doc(hidden)]
pub fn evaluate_outcome(ctx: &Ctx<'_>, name: &str, e: Expr) -> Result<CallOutcome, Error> {
    run_intrinsic(ctx, name, &[Value::Expr(e)], Default::default(), |ctx| {
        let value = evaluate_incomplete(ctx, e)?;
        Ok(Value::Expr(release(ctx, value)?))
    })
}

/// Dynamic evaluation also returns completed scalars, lists and truth values.
#[doc(hidden)]
pub fn evaluate_dynamic(ctx: &Ctx<'_>, e: Expr) -> Result<(CallOutcome, Option<String>), Error> {
    match crate::retry::retry_value(ctx, e) {
        Ok(Some((outcome, name))) => Ok((outcome, Some(name))),
        Ok(None) => evaluate_outcome(ctx, "evaluate", e).map(|result| (result, None)),
        Err(error) => crate::capture_interrupt(ctx, "evaluate", &[Value::Expr(e)], Err(error))
            .map(|result| (result, None)),
    }
}

fn release(ctx: &Ctx<'_>, root: Expr) -> Result<Expr, Error> {
    let held = |e| Ok::<_, Error>(ctx.facts(e)?.bits.contains(FactBits::HAS_HOLD));
    if !held(root)? {
        return Ok(root);
    }
    let mut memo = HashMap::new();
    let mut stack = vec![(root, false)];
    while let Some((e, rebuilding)) = stack.pop() {
        if memo.contains_key(&e) || !held(e)? {
            continue;
        }
        ctx.check()?;
        let node = ctx.view(e)?;
        if !rebuilding {
            stack.push((e, true));
            let mut push = |children: &[Expr]| stack.extend(children.iter().map(|&x| (x, false)));
            match node {
                NodeView::Call { arguments, .. } => push(arguments),
                NodeView::Apply { head, arguments } => {
                    push(arguments);
                    stack.push((head, false));
                }
                NodeView::Guarded { value, conditions } => {
                    push(conditions);
                    stack.push((value, false));
                }
                NodeView::Lambda { body, .. } | NodeView::Operator { formula: body, .. } => {
                    stack.push((body, false));
                }
                _ => {}
            }
            continue;
        }
        let one = |e| memo.get(&e).copied().unwrap_or(e);
        let all = |items: &[Expr]| items.iter().copied().map(one).collect::<Vec<_>>();
        let result = match node {
            NodeView::Call {
                function,
                arguments: [value],
            } if function == BuiltinFunction::Hold.id() => one(*value),
            NodeView::Call {
                function,
                arguments,
            } => ctx.construct(function, &all(arguments))?,
            NodeView::Apply { head, arguments } => ctx.apply(one(head), &all(arguments))?,
            NodeView::Guarded { value, conditions } => ctx.guarded(one(value), &all(conditions))?,
            NodeView::Lambda { arity, body } => ctx.lambda(arity, one(body))?,
            NodeView::Operator { formula, .. } => {
                // A changed formula cannot claim the original workspace name.
                ctx.restore_operator(None, one(formula))?
            }
            _ => e,
        };
        memo.insert(e, result);
    }
    Ok(memo[&root])
}
