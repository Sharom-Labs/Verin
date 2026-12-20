//! The certificate of an antiderivative, recorded as a step while
//! recording is on. Kind `antiderivative` (format version 1, owned by
//! `verin-checking`), with the claim `tuple(integrand, variable, result)`:
//! wherever the result's guards hold and the result is differentiable, its
//! derivative is the integrand. The payload starts with those three values;
//! a recorded Rubi answer may append a witness for Lean replay.

use verin_kernel::{
    BuiltinFunction, Certificate, Ctx, Error, Expr, Integer, NodeView, RuleTheorem, StandardDomain,
    Step, Value,
};

pub(crate) fn record(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    integrand: Expr,
    variable: Expr,
    result: Expr,
    citations: &[crate::rubi::Citation],
    rubi: bool,
) -> Result<(), Error> {
    let (Some(operation), Some(kind)) = (
        ctx.operation("integrate"),
        ctx.registry().certificate_kind("antiderivative"),
    ) else {
        return Ok(());
    };
    let tuple = |items: &[Expr]| ctx.construct_builtin(BuiltinFunction::Tuple, items);
    let mut payload = vec![integrand, variable, result];
    let claim = ctx.claim_call(BuiltinFunction::Tuple, &payload)?;
    // Tuples lift guards. Encode each step value with its own conditions so
    // a parent's guard is not accidentally used at a substituted coordinate.
    let pack = |e| match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => tuple(&[value, tuple(conditions)?]),
        _ => tuple(&[e, tuple(&[])?]),
    };
    if rubi && citations.iter().all(|c| c.replay.is_some()) {
        let steps = citations
            .iter()
            .filter_map(|c| c.replay.as_ref())
            .map(|step| {
                let residuals = step
                    .residuals
                    .iter()
                    .map(|&[f, value, at]| tuple(&[pack(f)?, pack(value)?, pack(at)?]))
                    .collect::<Result<Vec<_>, _>>()?;
                tuple(&[
                    ctx.integer(Integer::from_i64(step.rule as i64))?,
                    pack(step.integrand)?,
                    pack(step.result)?,
                    tuple(
                        &step
                            .bindings
                            .iter()
                            .copied()
                            .map(pack)
                            .collect::<Result<Vec<_>, _>>()?,
                    )?,
                    tuple(&residuals)?,
                    tuple(
                        &step
                            .nonzero
                            .iter()
                            .copied()
                            .map(pack)
                            .collect::<Result<Vec<_>, _>>()?,
                    )?,
                    ctx.integer(Integer::from_i64(i64::from(step.fractional)))?,
                ])
            })
            .collect::<Result<Vec<_>, Error>>()?;
        payload.push(tuple(&steps)?);
    }
    let mut cites = vec![RuleTheorem("Verin.Rules.antiderivativeCertificate".into())];
    if ctx
        .facts(variable)?
        .domain
        .standard
        .contains(StandardDomain::REALS)
        && uses_log_abs(ctx, result)?
    {
        cites.push(RuleTheorem("Verin.Rules.antiderivativeLogAbs".into()));
    }
    // `method="rubi"`: the Lean theorems of the OSR rules applied (v1, or
    // `fractional_powers/1` for non-integer exponents; one complex case is
    // Verin's own `Verin.Rules.Rubi.`), each once, in order of first use.
    for citation in citations {
        let theorem = RuleTheorem(citation.theorem.into());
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
        let claim = ctx.claim_call(BuiltinFunction::Tuple, &[payload[0], payload[1], result])?;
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
