//! Certificates, recorded as steps while recording is on. Kind
//! `root_isolation` (format version 1), payload `[p, value...]`: `p` the
//! polynomial as `#1 ↦ p(#1)`, then the result's roots in root order. The
//! checker (in `cedar-checking`) confirms each value is a root of `p` in
//! the claimed position.

use cedar_kernel::{BuiltinFunction, Certificate, Ctx, Error, Expr, Step, Value};

pub(crate) fn record(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Value],
    output: &Value,
    polynomial: Expr,
) -> Result<(), Error> {
    if !ctx.recording() {
        return Ok(());
    }
    let (Some(operation), Some(kind)) = (
        ctx.operation(operation),
        ctx.registry().certificate_kind("root_isolation"),
    ) else {
        return Ok(());
    };
    let mut payload = vec![polynomial];
    match output {
        Value::Expr(value) => payload.push(*value),
        Value::List(values) => {
            for value in values {
                if let Value::Expr(value) = value {
                    payload.push(*value);
                }
            }
        }
        _ => {}
    }
    let claim = ctx.construct_builtin(BuiltinFunction::Tuple, &payload)?;
    ctx.record(|| Step {
        operation,
        inputs: inputs.to_vec(),
        output: output.clone(),
        rule: None,
        certificate: Some(Certificate {
            kind,
            claim,
            payload,
            cites: Vec::new(),
        }),
    });
    Ok(())
}
