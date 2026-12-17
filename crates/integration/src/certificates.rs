//! The certificate of an antiderivative, recorded as a step while
//! recording is on. Kind `antiderivative` (format version 1, owned by
//! `cedar-checking`), payload `[integrand, variable, result]`, stated as
//! the claim `tuple(payload...)`: wherever the result's guards hold and
//! the result is differentiable, its derivative is the integrand.

use cedar_kernel::{BuiltinFunction, Certificate, Ctx, Error, Expr, Step, Value};

pub(crate) fn record(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    integrand: Expr,
    variable: Expr,
    result: Expr,
) -> Result<(), Error> {
    let (Some(operation), Some(kind)) = (
        ctx.operation("integrate"),
        ctx.registry().certificate_kind("antiderivative"),
    ) else {
        return Ok(());
    };
    let payload = vec![integrand, variable, result];
    let claim = ctx.construct_builtin(BuiltinFunction::Tuple, &payload)?;
    ctx.record(|| Step {
        operation,
        inputs: inputs.to_vec(),
        output: Value::Expr(result),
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
