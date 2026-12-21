//! Explicit evaluation observes pending operations or retries stopped calls,
//! then releases holds and finishes compact exact computations.
//! Ordinary observation never releases holds.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, IdMap, NodeView, Value};

use crate::{CallOutcome, evaluate_incomplete, run_intrinsic};

/// The shared evaluation body, also used by sessions that support resuming.
#[doc(hidden)]
pub fn evaluate_outcome(ctx: &Ctx<'_>, name: &str, e: Expr) -> Result<CallOutcome, Error> {
    run_intrinsic(ctx, name, &[Value::Expr(e)], Default::default(), |ctx| {
        let value = evaluate_incomplete(ctx, e)?;
        Ok(Value::Expr(materialize(ctx, value)?))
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

fn materialize(ctx: &Ctx<'_>, root: Expr) -> Result<Expr, Error> {
    let stopped = ctx.registry().property_key("unevaluated_operation");
    let mut memo = EvaluationMemo::new(root);
    let mut stack = vec![(root, false)];
    while let Some((e, rebuilding)) = stack.pop() {
        if !rebuilding && memo.get(e).is_some() {
            continue;
        }
        ctx.check()?;
        let node = ctx.view(e)?;
        if !rebuilding {
            if let NodeView::Call { function, .. } = node
                && let Some(verin_kernel::PropertyValue::Text(reason)) =
                    stopped.and_then(|key| ctx.property(function, key))
                && verin_incomplete::Reason::from_key(reason).is_some()
            {
                // A diagnostic's inputs are an inert retry recipe, not work
                // the exact evaluator or hold release may do independently.
                memo.insert(e, e);
                continue;
            }
            let children = |stack: &mut Vec<_>, edges: &[Expr]| {
                stack.extend(edges.iter().map(|&child| (child, false)));
            };
            match node {
                NodeView::Call { arguments, .. } => {
                    stack.push((e, true));
                    children(&mut stack, arguments);
                }
                NodeView::Apply { head, arguments } => {
                    stack.push((e, true));
                    children(&mut stack, arguments);
                    stack.push((head, false));
                }
                NodeView::Guarded { value, conditions } => {
                    stack.push((e, true));
                    children(&mut stack, conditions);
                    stack.push((value, false));
                }
                NodeView::Lambda { body, .. } | NodeView::Operator { formula: body, .. } => {
                    stack.push((e, true));
                    stack.push((body, false));
                }
                // A leaf has neither a changed child nor a call to finish.
                _ => {
                    memo.insert(e, e);
                }
            }
            continue;
        }
        let one = |e| memo.get(e).unwrap_or(e);
        let all = |items: &[Expr]| items.iter().copied().map(one).collect::<Vec<_>>();
        let result = match node {
            NodeView::Call {
                function,
                arguments: [value],
            } if function == BuiltinFunction::Hold.id() => one(*value),
            NodeView::Call {
                function,
                arguments,
            } => {
                let rebuilt = if arguments.iter().any(|&arg| one(arg) != arg) {
                    ctx.construct(function, &all(arguments))?
                } else {
                    e
                };
                verin_core_functions::evaluate_exact_call(ctx, rebuilt)?
            }
            NodeView::Apply { head, arguments }
                if one(head) != head || arguments.iter().any(|&arg| one(arg) != arg) =>
            {
                ctx.apply(one(head), &all(arguments))?
            }
            NodeView::Guarded { value, conditions }
                if one(value) != value || conditions.iter().any(|&arg| one(arg) != arg) =>
            {
                ctx.guarded(one(value), &all(conditions))?
            }
            NodeView::Lambda { arity, body } if one(body) != body => {
                ctx.lambda(arity, one(body))?
            }
            NodeView::Operator { formula, .. } if one(formula) != formula => {
                // A changed formula cannot claim the original workspace name.
                ctx.restore_operator(None, one(formula))?
            }
            _ => e,
        };
        memo.insert(e, result);
    }
    Ok(memo.get(root).expect("the root was materialized"))
}

// The common small DAG needs no hashing or heap storage for its memo. On
// overflow, move to the same identifier map used for large traversals.
const INLINE: usize = 16;

struct EvaluationMemo {
    input: [Expr; INLINE],
    output: [Expr; INLINE],
    used: usize,
    spilled: Option<IdMap<Expr, Expr>>,
}

impl EvaluationMemo {
    fn new(root: Expr) -> Self {
        Self {
            input: [root; INLINE],
            output: [root; INLINE],
            used: 0,
            spilled: None,
        }
    }

    #[inline]
    fn get(&self, e: Expr) -> Option<Expr> {
        if let Some(map) = &self.spilled {
            return map.get(&e).copied();
        }
        let i = self.input[..self.used]
            .iter()
            .position(|&input| input == e)?;
        Some(self.output[i])
    }

    fn insert(&mut self, e: Expr, result: Expr) {
        if let Some(map) = &mut self.spilled {
            map.insert(e, result);
        } else if self.used != INLINE {
            self.input[self.used] = e;
            self.output[self.used] = result;
            self.used += 1;
        } else {
            let mut map = IdMap::with_capacity_and_hasher(INLINE + 1, Default::default());
            map.extend(self.input.into_iter().zip(self.output));
            map.insert(e, result);
            self.spilled = Some(map);
        }
    }
}
