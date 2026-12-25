//! Certificates for results, recorded as steps while recording is on.
//! Kinds and formats belong to `verin-checking`; nothing here runs when
//! recording is off.
//!
//! Payloads (format version 1):
//! - `determinant`: `[matrix, determinant]`;
//! - `inverse`: `[matrix, inverse]`;
//! - `linear_solution`: `[matrix, right_side, solution]`;
//! - `row_reduction`: `[matrix, answer, transform]` with
//!   `transform · matrix = answer.matrix` (numbers-only matrices) or
//!   `[matrix, answer]`, with the pivot list included in `answer`;
//! - `kernel_vectors`: `[matrix, vector...]`;
//! - `characteristic_polynomial`: `[matrix, variable, polynomial]`.

use verin_kernel::{BuiltinFunction, Certificate, Ctx, Error, Expr, Step, Value};

/// Records `operation(inputs) = output` with a certificate of `kind`
/// whose claim is `tuple(inputs..., output)`.
pub(crate) fn record(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Value],
    output: &Value,
    kind: &str,
    payload: impl FnOnce() -> Result<Vec<Expr>, Error>,
) -> Result<(), Error> {
    if !ctx.recording() {
        return Ok(());
    }
    let (Some(operation), Some(kind)) = (
        ctx.operation(operation),
        ctx.registry().certificate_kind(kind),
    ) else {
        return Ok(());
    };
    let payload = payload()?;
    let claim = ctx.claim_call(BuiltinFunction::Tuple, &payload)?;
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
