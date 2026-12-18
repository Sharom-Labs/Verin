//! The certificate of a solution, recorded as a step while recording is
//! on. Kind `solution_set` (format version 1, owned by `verin-checking`),
//! payload `[equations, tuple(unknowns...), result]`, stated as the claim
//! `tuple(payload...)`: every solution the result lists satisfies the
//! equations under its case's condition.

use verin_kernel::{BuiltinFunction, Certificate, Ctx, Error, Expr, Step, Value};

pub(crate) fn record(ctx: &Ctx<'_>, inputs: &[Value], result: Expr) -> Result<(), Error> {
    let (Some(operation), Some(kind)) = (
        ctx.operation("solve"),
        ctx.registry().certificate_kind("solution_set"),
    ) else {
        return Ok(());
    };
    let [Value::Expr(equations), Value::List(unknowns), _, ..] = inputs else {
        return Ok(());
    };
    let mut items = Vec::with_capacity(unknowns.len());
    for unknown in unknowns {
        if let Value::Expr(e) = unknown {
            items.push(*e);
        }
    }
    let unknowns = ctx.construct_builtin(BuiltinFunction::Tuple, &items)?;
    let payload = vec![*equations, unknowns, result];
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
