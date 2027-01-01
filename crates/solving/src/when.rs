//! `when(solution, condition)`: the cases compatible with `condition`.
//! A case whose condition the facts of `condition` refute is dropped; one
//! they prove keeps `condition` as its condition; any other keeps both.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView, Value};

use crate::build;
use crate::value::{self, Case};

pub(crate) fn when_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(solution), Value::Expr(condition)] = arguments else {
        return Err(crate::invalid(
            "expression",
            "when takes a solution and a condition",
        ));
    };
    let solution = ctx.force(*solution)?;
    let Some(parts) = value::parts(ctx, solution)? else {
        return Err(crate::invalid(
            "expression",
            "when selects the cases of a Solution (the value solve returns)",
        ));
    };
    let mut cases = Vec::with_capacity(parts.cases.len());
    for case in parts.cases {
        match implied(ctx, *condition, case.condition)? {
            Some(true) => cases.push(Case {
                condition: *condition,
                set: case.set,
            }),
            Some(false) => {}
            None => {
                if let Some(both) = build::conjunction(ctx, &[*condition, case.condition])? {
                    cases.push(Case {
                        condition: both,
                        set: case.set,
                    });
                }
            }
        }
    }
    if cases.is_empty() {
        return Err(crate::invalid(
            "condition",
            "no case of this solution is compatible with the condition",
        ));
    }
    let mut result = value::solution(ctx, &parts.equations, &parts.unknowns, &cases)?;
    if !parts.guards.is_empty() {
        result = ctx.guarded(result, &parts.guards)?;
    }
    Ok(Value::Expr(result))
}

/// Whether `given` proves `condition` (`Some(true)`), refutes it
/// (`Some(false)`), or neither, from the facts `given` attaches.
fn implied(ctx: &Ctx<'_>, given: Expr, condition: Expr) -> Result<Option<bool>, Error> {
    let one = build::integer(ctx, 1)?;
    let zero = build::integer(ctx, 0)?;
    let probe = ctx.construct_builtin(
        BuiltinFunction::Piecewise,
        &[one, condition, zero, build::truth(ctx, true)?],
    )?;
    let assumed = match ctx.call_named("assume", &[Value::Expr(probe), Value::Expr(given)]) {
        Ok(Value::Expr(e)) => e,
        Ok(_) => return Ok(None),
        Err(error) if matches!(error.kind, verin_kernel::ErrorKind::Undefined { .. }) => {
            return Ok(Some(false));
        }
        Err(error) => return Err(error),
    };
    // A guard that `given` doesn't state says where `condition` is defined.
    // There it may be true, and elsewhere it isn't: that proves nothing.
    let (assumed, stated) = match ctx.view(assumed)? {
        NodeView::Guarded { value, conditions } => {
            let parts = match ctx.view(given)? {
                NodeView::Call {
                    function,
                    arguments,
                } if function == BuiltinFunction::And.id() => arguments,
                _ => std::slice::from_ref(&given),
            };
            (value, conditions.iter().all(|c| parts.contains(c)))
        }
        _ => (assumed, true),
    };
    Ok(if assumed == one && !stated {
        None
    } else if assumed == one {
        Some(true)
    } else if assumed == zero {
        Some(false)
    } else {
        None
    })
}
