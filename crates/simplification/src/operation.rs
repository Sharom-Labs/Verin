//! The `simplify` operation: arguments, the engine, and recording.

use cedar_kernel::{Ctx, Error, Value};

use crate::engine::simplify_with_report;
use crate::invalid;
use crate::options::Options;

/// `simplify(expression, method, method_exclude, strategy, budget)`; the
/// options may be left off from the end.
pub(crate) fn simplify_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let Some((Value::Expr(expression), rest)) = arguments.split_first() else {
        return Err(invalid("expression", "simplify takes one expression"));
    };
    let options = Options::from_arguments(ctx, rest)?;
    let (result, report) = simplify_with_report(ctx, *expression, &options)?;
    if ctx.recording() && result != *expression {
        crate::report::record(ctx, arguments, *expression, result, &report.steps)?;
    }
    Ok(Value::Expr(result))
}
