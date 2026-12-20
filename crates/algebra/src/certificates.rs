//! Certificates for results, recorded as steps while recording is on.
//! Their kinds and formats are `verin-checking`'s (see its
//! `check_certificate`); nothing here runs when recording is off.

use verin_kernel::{BuiltinFunction, Certificate, Ctx, Error, Expr, RuleTheorem, Step, Value};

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
    if ctx.operation(operation).is_none() || ctx.registry().certificate_kind(kind).is_none() {
        return Ok(());
    }
    let claim = match inputs {
        [input] => ctx.claim_call(BuiltinFunction::Equal, &[*input, output])?,
        _ => {
            let mut items = inputs.to_vec();
            items.push(output);
            ctx.claim_call(BuiltinFunction::Tuple, &items)?
        }
    };
    let inputs: Vec<Value> = inputs.iter().map(|&e| Value::Expr(e)).collect();
    record_step(
        ctx,
        operation,
        inputs,
        Value::Expr(output),
        claim,
        kind,
        payload,
    )
}

/// Records `operation(inputs) = output` with a certificate of `kind`
/// stating `claim` with `payload`, for outputs that are not expressions.
pub(crate) fn record_step(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: Vec<Value>,
    output: Value,
    claim: Expr,
    kind: &str,
    payload: Vec<Expr>,
) -> Result<(), Error> {
    // Only the complete rational basis payload has the cofactor rows.
    // Dimension uses this basis, but cites no theorem for the dimension rule itself.
    let rules: &[&str] = match kind {
        "groebner_basis" | "zero_dimensional" if payload.len() == 6 => &[
            "Verin.Rules.buchbergerCriterion",
            "Verin.Rules.groebnerBasisCertificate",
        ],
        "ideal_membership" => &[
            "Verin.Rules.buchbergerCriterion",
            "Verin.Rules.groebnerBasisCertificate",
            "Verin.Rules.idealMembershipCertificate",
        ],
        _ => &[],
    };
    let (Some(operation), Some(kind)) = (
        ctx.operation(operation),
        ctx.registry().certificate_kind(kind),
    ) else {
        return Ok(());
    };
    ctx.record(|| Step {
        operation,
        inputs,
        output,
        rule: None,
        certificate: Some(Certificate {
            kind,
            claim,
            payload,
            cites: rules.iter().map(|&name| RuleTheorem(name.into())).collect(),
        }),
    });
    Ok(())
}
