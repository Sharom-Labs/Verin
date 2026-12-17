//! Certificates for results, recorded as steps while recording is on.
//! Their kinds and formats are `cedar-checking`'s (see its
//! `check_certificate`); nothing here runs when recording is off.

use cedar_kernel::{BuiltinFunction, Certificate, Ctx, Error, Expr, Step, Value};

/// Records `operation(inputs) = output` with a certificate of `kind`
/// stating `claim` (default: `inputs[0] = output`) with `payload`.
pub(crate) fn record(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Expr],
    output: Expr,
    kind: &str,
    payload: Vec<Expr>,
) -> Result<(), Error> {
    let (Some(operation), Some(kind)) = (
        ctx.operation(operation),
        ctx.registry().certificate_kind(kind),
    ) else {
        return Ok(());
    };
    let claim = match inputs {
        [input] => ctx.construct_builtin(BuiltinFunction::Equal, &[*input, output])?,
        _ => {
            let mut items = inputs.to_vec();
            items.push(output);
            ctx.construct_builtin(BuiltinFunction::Tuple, &items)?
        }
    };
    ctx.record(|| Step {
        operation,
        inputs: inputs.iter().map(|&e| Value::Expr(e)).collect(),
        output: Value::Expr(output),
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
