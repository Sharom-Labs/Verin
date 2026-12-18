//! The `simplify` operation: arguments, the engine, and recording.

use cedar_kernel::{Ctx, Error, Value};

use crate::engine::simplify_impl;
use crate::invalid;
use crate::options::Options;

/// `simplify(expression, method, method_exclude, strategy, budget)`; the
/// options may be left off from the end.
pub(crate) fn simplify_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let Some((Value::Expr(expression), rest)) = arguments.split_first() else {
        return Err(invalid("expression", "simplify takes one expression"));
    };
    let options = Options::from_arguments(ctx, rest)?;
    let (result, report) = simplify_impl(ctx, *expression, &options, true)?;
    if ctx.recording() && result != *expression {
        crate::report::record(ctx, arguments, *expression, result, &report.steps)?;
    }
    Ok(Value::Expr(result))
}

/// Absent or exact work-unit stops are deterministic. Duration and combined
/// budgets skip the result cache, even when the same call finished before.
pub(crate) fn deterministic(_: &Ctx<'_>, arguments: &[Value]) -> bool {
    matches!(
        arguments.get(4),
        None | Some(Value::Nothing | Value::Integer(_))
    )
}
