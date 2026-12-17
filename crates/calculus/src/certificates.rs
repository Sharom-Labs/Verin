//! Certificates for results, recorded as steps while recording is on.
//! Kinds and formats belong to `cedar-checking`; nothing here runs when
//! recording is off.
//!
//! Payloads (format version 1), stated as the claim `tuple(payload...)`:
//! - `derivative`: `[expression, variable, order, result]`;
//! - `jacobian`: `[matrix, tuple(variables...), result]`;
//! - `series_expansion`: `[expression, variable, at, up_to, side, result]`;
//! - `limit`: `[expression, variable, to, side, result]`.

use cedar_kernel::{
    BuiltinFunction, Certificate, Ctx, Error, Expr, Integer, RuleTheorem, Step, Value,
};

/// Rule references are not a proof of the whole DAG; the independent
/// Taylor checker still determines the certificate's evidence level.
#[cold]
pub(crate) fn cite(cites: &mut Vec<RuleTheorem>, name: &'static str) {
    if !cites.iter().any(|t| t.0 == name) {
        cites.push(RuleTheorem(name.into()));
    }
}

pub(crate) fn record_derivative(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    expression: Expr,
    variable: Expr,
    order: i64,
    result: Expr,
    cites: Vec<RuleTheorem>,
) -> Result<(), Error> {
    let order = ctx.integer(Integer::from_i64(order))?;
    record(
        ctx,
        "derivative",
        inputs,
        result,
        "derivative",
        vec![expression, variable, order, result],
        cites,
    )
}

pub(crate) fn record_jacobian(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    matrix: Expr,
    variables: &[Expr],
    result: Expr,
    cites: Vec<RuleTheorem>,
) -> Result<(), Error> {
    let variables = ctx.construct_builtin(BuiltinFunction::Tuple, variables)?;
    record(
        ctx,
        "jacobian",
        inputs,
        result,
        "jacobian",
        vec![matrix, variables, result],
        cites,
    )
}

/// `series_expansion`: `[expression, variable, at, up_to, side, result]`
/// (side as `-1`, `0`, `1`; `at` and `up_to` as given, `0` and the result's
/// cutoff when absent).
pub(crate) fn record_series(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    expression: Expr,
    result: Expr,
    cites: Vec<RuleTheorem>,
) -> Result<(), Error> {
    let [_, Value::Expr(variable), at, up_to, Value::Text(side)] = inputs else {
        return Ok(());
    };
    let at = match at {
        Value::Expr(a) => *a,
        _ => ctx.integer(Integer::ZERO)?,
    };
    let up_to = match up_to {
        Value::Expr(u) => *u,
        _ => return Ok(()),
    };
    let side = ctx.integer(Integer::from_i64(match side.as_str() {
        "left" => -1,
        "right" => 1,
        _ => 0,
    }))?;
    record(
        ctx,
        "series_expansion",
        inputs,
        result,
        "series_expansion",
        vec![expression, *variable, at, up_to, side, result],
        cites,
    )
}

/// `limit`: `[expression, variable, to, side, result]` (side as `-1`, `0`,
/// `1`).
pub(crate) fn record_limit(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    expression: Expr,
    result: Expr,
    cites: Vec<RuleTheorem>,
) -> Result<(), Error> {
    let [_, Value::Expr(variable), Value::Expr(to), Value::Text(side)] = inputs else {
        return Ok(());
    };
    let side = ctx.integer(Integer::from_i64(match side.as_str() {
        "left" => -1,
        "right" => 1,
        _ => 0,
    }))?;
    record(
        ctx,
        "limit",
        inputs,
        result,
        "limit",
        vec![expression, *variable, *to, side, result],
        cites,
    )
}

fn record(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Value],
    output: Expr,
    kind: &str,
    payload: Vec<Expr>,
    cites: Vec<RuleTheorem>,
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
            cites,
        }),
    });
    Ok(())
}
