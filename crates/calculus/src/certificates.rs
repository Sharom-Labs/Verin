//! Certificates for results, recorded as steps while recording is on.
//! Kinds and formats belong to `cedar-checking`; nothing here runs when
//! recording is off.
//!
//! Payloads (format version 1), stated as the claim `tuple(payload...)`:
//! - `derivative`: `[expression, variable, order, result]`;
//! - `jacobian`: `[matrix, tuple(variables...), result]`.

use cedar_kernel::{
    BuiltinFunction, Certificate, Ctx, Error, Expr, Integer, Step, Value,
};

pub(crate) fn record_derivative(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    expression: Expr,
    variable: Expr,
    order: i64,
    result: Expr,
) -> Result<(), Error> {
    let order = ctx.integer(Integer::from_i64(order))?;
    record(
        ctx,
        "derivative",
        inputs,
        result,
        "derivative",
        vec![expression, variable, order, result],
    )
}

pub(crate) fn record_jacobian(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    matrix: Expr,
    variables: &[Expr],
    result: Expr,
) -> Result<(), Error> {
    let variables = ctx.construct_builtin(BuiltinFunction::Tuple, variables)?;
    record(
        ctx,
        "jacobian",
        inputs,
        result,
        "jacobian",
        vec![matrix, variables, result],
    )
}

fn record(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Value],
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
    let claim = ctx.construct_builtin(BuiltinFunction::Tuple, &payload)?;
    ctx.record(|| Step {
        operation,
        inputs: inputs.to_vec(),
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
