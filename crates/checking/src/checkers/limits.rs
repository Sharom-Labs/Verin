//! The `limit_leading_terms` checker of `limit` (claim and certificate kind
//! `limit`, payload `[expression, variable, to, side, result]`).
//!
//! Built so far: an unevaluated `limit(...)` claims nothing, so it holds.
//! Every decided answer is `unsupported` until the independent checks of
//! docs/design/limits.md (exact leading terms of rational functions, the
//! recorded series claims) are built; a sampled evaluation near the point
//! would be evidence, never proof, and is not used.

use cedar_kernel::{Ctx, Error, EvidenceLevel, Expr, NodeView, Value};

use super::Checks;

/// The certificate and claim kind.
pub const LIMIT: &str = "limit";
/// The checker's name.
pub const LIMIT_LEADING_TERMS: &str = "limit_leading_terms";

pub(crate) const CHECKS: Checks = Checks {
    operations: &[("limit", LIMIT_LEADING_TERMS, Some(check_limit))],
    certificates: &[(LIMIT, Some(|ctx, c| check_limit_payload(ctx, &c.payload)))],
};

fn level(ctx: &Ctx<'_>, result: Expr) -> Result<EvidenceLevel, Error> {
    let unevaluated = ctx.registry().function(LIMIT);
    Ok(match ctx.view(result)? {
        NodeView::Call { function, .. } if Some(function) == unevaluated => {
            EvidenceLevel::CedarProved
        }
        _ => EvidenceLevel::Unsupported,
    })
}

pub(crate) fn check_limit(
    ctx: &Ctx<'_>,
    _inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    match output {
        Value::Expr(result) => level(ctx, *result),
        _ => Ok(EvidenceLevel::Unsupported),
    }
}

pub(crate) fn check_limit_payload(ctx: &Ctx<'_>, payload: &[Expr]) -> Result<EvidenceLevel, Error> {
    match payload {
        [_, _, _, _, result] => level(ctx, *result),
        _ => Ok(EvidenceLevel::Unsupported),
    }
}
