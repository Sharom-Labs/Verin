//! The certificate of an antiderivative, recorded as a step while
//! recording is on. Kind `antiderivative` (format version 1, owned by
//! `cedar-checking`), payload `[integrand, variable, result]`, stated as
//! the claim `tuple(payload...)`: wherever the result's guards hold and
//! the result is differentiable, its derivative is the integrand.

use cedar_kernel::{
    BuiltinFunction, Certificate, Ctx, Error, Expr, NodeView, RuleTheorem, StandardDomain, Step,
    Value,
};

pub(crate) fn record(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    integrand: Expr,
    variable: Expr,
    result: Expr,
    citations: &[crate::rubi::Citation],
) -> Result<(), Error> {
    let (Some(operation), Some(kind)) = (
        ctx.operation("integrate"),
        ctx.registry().certificate_kind("antiderivative"),
    ) else {
        return Ok(());
    };
    let payload = vec![integrand, variable, result];
    let claim = ctx.construct_builtin(BuiltinFunction::Tuple, &payload)?;
    let mut cites = vec![RuleTheorem("Cedar.Rules.antiderivativeCertificate".into())];
    if ctx
        .facts(variable)?
        .domain
        .standard
        .contains(StandardDomain::REALS)
        && uses_log_abs(ctx, result)?
    {
        cites.push(RuleTheorem("Cedar.Rules.antiderivativeLogAbs".into()));
    }
    // `method="rubi"`: the Lean theorems of the OSR rules applied
    // (OpenSymbolicRules/Lean at the pinned commit; `OSR.` names, never
    // `Cedar.Rules.`), each once, in order of first use.
    for citation in citations {
        let theorem = RuleTheorem(citation.theorem.clone().into());
        if !cites.contains(&theorem) {
            cites.push(theorem);
        }
    }
    ctx.record(|| Step {
        operation,
        inputs: inputs.to_vec(),
        output: Value::Expr(result),
        rule: None,
        certificate: Some(Certificate {
            kind,
            claim,
            payload,
            cites,
        }),
    });
    Ok(())
}

fn uses_log_abs(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    match ctx.view(e)? {
        NodeView::Guarded { value, .. } => uses_log_abs(ctx, value),
        NodeView::Call {
            function,
            arguments,
        } => {
            if function == BuiltinFunction::Log.id()
                && let NodeView::Call {
                    function: inner,
                    arguments: &[u],
                } = ctx.view(arguments[0])?
                && inner == BuiltinFunction::Magnitude.id()
                && ctx
                    .facts(u)?
                    .domain
                    .standard
                    .contains(StandardDomain::REALS)
            {
                return Ok(true);
            }
            if Some(function) != ctx.registry().function("integral") {
                for &a in arguments {
                    if uses_log_abs(ctx, a)? {
                        return Ok(true);
                    }
                }
            }
            Ok(false)
        }
        _ => Ok(false),
    }
}

/// Additional evidence about the held integral, not a replacement for
/// its ordinary derivative certificate. No Lean citation for Liouville.
pub(crate) fn negative(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    result: Expr,
    payload: Vec<Expr>,
) -> Result<(), Error> {
    if let (Some(operation), Some(kind)) = (
        ctx.operation("integrate"),
        ctx.registry().certificate_kind("not_elementary"),
    ) {
        let claim = ctx.construct_builtin(BuiltinFunction::Tuple, &payload[..2])?;
        ctx.record(|| Step {
            operation,
            inputs: inputs.to_vec(),
            output: Value::Expr(result),
            rule: None,
            certificate: Some(Certificate {
                kind,
                claim,
                payload,
                cites: vec![],
            }),
        });
    }
    Ok(())
}
