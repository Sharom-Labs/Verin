//! The `limit_leading_terms` checker of `limit` (claim and certificate kind
//! `limit`, payload `[expression, variable, to, side, result]`, the side as
//! `-1`, `0`, or `1`). It recomputes the limit from leading terms by code
//! that shares nothing with the engine's methods:
//!
//! - at a finite point ([`jets`]), the input as a quotient `N/D` of
//!   factors analytic at the point: the Taylor coefficients of `N` and `D`
//!   (forward-mode jets), their valuations (the first coefficients not
//!   exactly zero), and the quotient of their leading coefficients.
//!   Continuity is the case `D = 1`. A jet that is undefined (a branch
//!   point, an essential singularity, a cut the path leaves) says nothing.
//! - at `±∞` ([`rational`]), a rational function: degrees and leading
//!   coefficients of numerator and denominator, exactly.
//!
//! The expected outcome (a value, `±∞`, `complex_infinity`, or a
//! nonexistence with its one-sided limits) is compared with the claim:
//! `cedar_proved` requires replay through the extracted finite or pole
//! checker. Boxes and unreplayed arithmetic give at most numerical
//! evidence. A disagreement refutes. Inputs with parameters,
//! guarded or piecewise results, and the other methods (Gruntz, oscillation,
//! log-series) are `unsupported`. An unevaluated `limit(...)` claims
//! nothing, so it holds.

mod jets;
mod rational;

use cedar_kernel::{BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, NodeView, Value};

use super::Checks;
use super::evaluate::Evaluation;
use super::points::{applies_declared_function, symbols};

/// The certificate and claim kind.
pub const LIMIT: &str = "limit";
/// The checker's name.
pub const LIMIT_LEADING_TERMS: &str = "limit_leading_terms";

pub(crate) const CHECKS: Checks = Checks {
    verified: true,
    operations: &[("limit", LIMIT_LEADING_TERMS, Some(check_limit))],
    certificates: &[(
        LIMIT,
        Some(|ctx, c| check_limit_payload(ctx, &c.payload, c.claim)),
    )],
};

/// What the leading terms say the limit is.
pub(super) enum Expected {
    Value(Evaluation),
    /// `+∞` (1) or `-∞` (-1).
    Infinite(i8),
    ComplexInfinity,
    /// Different one-sided limits, each `±∞`.
    NoLimit {
        left: i8,
        right: i8,
    },
}

/// One limit problem, read from the inputs or the payload.
pub(super) struct Problem {
    pub(super) expression: Expr,
    pub(super) variable: Expr,
    pub(super) to: Expr,
    /// `-1` from the left, `1` from the right, `0` both sides.
    pub(super) side: i8,
    /// Whether the variable is real (both sides then means along the reals).
    pub(super) real_variable: bool,
}

impl Problem {
    /// Whether the approach is along the real line.
    pub(super) fn real_path(&self) -> bool {
        self.real_variable || self.side != 0
    }

    /// The outcome at a pole of order `order` whose leading coefficient
    /// has the sign `sign` (`None`: not real).
    pub(super) fn pole(&self, order: i64, sign: Option<i8>) -> Expected {
        let Some(sign) = sign else {
            return Expected::ComplexInfinity;
        };
        let left = if order % 2 == 0 { sign } else { -sign };
        match self.side {
            1 => Expected::Infinite(sign),
            -1 => Expected::Infinite(left),
            _ if !self.real_variable => Expected::ComplexInfinity,
            _ if left == sign => Expected::Infinite(sign),
            _ => Expected::NoLimit { left, right: sign },
        }
    }
}

pub(crate) fn check_limit(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (
        [
            Value::Expr(expression),
            Value::Expr(variable),
            Value::Expr(to),
            Value::Text(side),
        ],
        Value::Expr(result),
    ) = (inputs, output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let side = match side.as_str() {
        "left" => -1,
        "right" => 1,
        "both" => 0,
        _ => return Ok(EvidenceLevel::Unsupported),
    };
    let side_code = ctx.integer(cedar_kernel::Integer::from_i64(i64::from(side)))?;
    let claim = ctx.construct_builtin(
        BuiltinFunction::Tuple,
        &[*expression, *variable, *to, side_code, *result],
    )?;
    check(ctx, *expression, *variable, *to, side, *result, claim)
}

pub(crate) fn check_limit_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
    claim: Expr,
) -> Result<EvidenceLevel, Error> {
    let &[expression, variable, to, side, result] = payload else {
        return Ok(EvidenceLevel::Failed);
    };
    let side = match ctx.view(side)? {
        NodeView::Integer(n) if matches!(n.to_i64(), Some(-1..=1)) => n.signum() as i8,
        _ => return Ok(EvidenceLevel::Failed),
    };
    check(ctx, expression, variable, to, side, result, claim)
}

fn check(
    ctx: &Ctx<'_>,
    expression: Expr,
    variable: Expr,
    to: Expr,
    side: i8,
    result: Expr,
    claim: Expr,
) -> Result<EvidenceLevel, Error> {
    if is_call_of(ctx, result, "limit")? {
        // An unevaluated limit is true only of this problem: its
        // arguments must be exactly the problem's (B7 in
        // docs/design/checker-extraction.md).
        let NodeView::Call { arguments, .. } = ctx.view(result)? else {
            return Ok(EvidenceLevel::Unsupported);
        };
        let side_matches = match arguments {
            [_, _, _] => side == 0,
            [_, _, _, code] => matches!(ctx.view(*code)?, NodeView::Integer(n)
                if side != 0 && n.to_i64() == Some(i64::from(side))),
            _ => false,
        };
        return Ok(
            if side_matches && arguments[..3] == [expression, variable, to] {
                EvidenceLevel::CedarProved
            } else {
                EvidenceLevel::Unsupported
            },
        );
    }
    let NodeView::Symbol(variable_id) = ctx.view(variable)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    // No parameters: every symbol of the input, the point, and the result
    // is the variable.
    let found = symbols(ctx, &[expression, to])?;
    // A nonexistence repeats the problem: only its evidence is a claim.
    let claimed = match ctx.view(result)? {
        NodeView::Call { arguments, .. } if is_call_of(ctx, result, "no_limit")? => {
            // Distinct one-sided poles can witness nonexistence only for
            // this two-sided problem, not a different one with the same signs.
            let &[e, x, a, evidence] = arguments else {
                return Ok(EvidenceLevel::Unsupported);
            };
            if (e, x, a, side) != (expression, variable, to, 0) {
                return Ok(EvidenceLevel::Unsupported);
            }
            evidence
        }
        _ => result,
    };
    if found.iter().any(|&(id, _)| id != variable_id) || !symbols(ctx, &[claimed])?.is_empty() {
        return Ok(EvidenceLevel::Unsupported);
    }
    // Declared functions are random samples, not parameters the jets can
    // decide for every function (B3 in docs/design/checker-extraction.md).
    if applies_declared_function(ctx, &[expression, to, claimed])? {
        return Ok(EvidenceLevel::Unsupported);
    }
    // A guard on the input (a domain, a denominator, a cut condition)
    // restricts where it is defined; the jets don't read guards, so the
    // check keeps them by declining.
    if has_guards(ctx, expression)? {
        return Ok(EvidenceLevel::Unsupported);
    }
    let real_variable = ctx
        .facts(variable)?
        .domain
        .standard
        .contains(cedar_kernel::StandardDomain::REALS);
    let problem = Problem {
        expression,
        variable,
        to,
        side,
        real_variable,
    };
    let infinite = infinity_sign(ctx, to)?;
    match infinite {
        Some(direction) => rational::check(ctx, &problem, direction, result, claim),
        None => jets::check(ctx, &problem, result, claim),
    }
}

/// The claim disagrees with the exact leading terms.
pub(super) fn refuted(claim: Expr) -> Error {
    Error::new(
        cedar_kernel::ErrorKind::ClaimRefuted {
            claim,
            counterexample: None,
        },
        "internal error: the checker refuted a limit by its leading terms; please report this bug",
    )
}

/// Whether `e` has a guarded node anywhere.
fn has_guards(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let mut stack = vec![e];
    let mut seen = std::collections::HashSet::new();
    while let Some(node) = stack.pop() {
        if !seen.insert(node) {
            continue;
        }
        match ctx.view(node)? {
            NodeView::Guarded { .. } => return Ok(true),
            NodeView::Call { arguments, .. } | NodeView::Apply { arguments, .. } => {
                stack.extend_from_slice(arguments)
            }
            _ => {}
        }
    }
    Ok(false)
}

/// `1` for `∞`, `-1` for `-∞`, `None` for anything else.
pub(super) fn infinity_sign(ctx: &Ctx<'_>, e: Expr) -> Result<Option<i8>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call { function, .. } if function == BuiltinFunction::Infinity.id() => Some(1),
        NodeView::Call { function, .. } if function == BuiltinFunction::NegativeInfinity.id() => {
            Some(-1)
        }
        _ => None,
    })
}

pub(super) fn is_call_of(ctx: &Ctx<'_>, e: Expr, name: &str) -> Result<bool, Error> {
    let wanted = ctx.registry().function(name);
    Ok(matches!(ctx.view(e)?, NodeView::Call { function, .. } if Some(function) == wanted))
}

/// How the claimed result compares with the expected outcome, when the
/// expected outcome is not a value.
pub(super) fn matches_outcome(
    ctx: &Ctx<'_>,
    expected: &Expected,
    result: Expr,
) -> Result<bool, Error> {
    let complex = matches!(
        ctx.view(result)?,
        NodeView::Call { function, .. } if function == BuiltinFunction::ComplexInfinity.id()
    );
    Ok(match expected {
        Expected::Value(_) => false,
        Expected::Infinite(sign) => infinity_sign(ctx, result)? == Some(*sign),
        Expected::ComplexInfinity => complex,
        Expected::NoLimit { left, right } => {
            if !is_call_of(ctx, result, "no_limit")? {
                return Ok(false);
            }
            let NodeView::Call { arguments, .. } = ctx.view(result)? else {
                return Ok(false);
            };
            let Some(&evidence) = arguments.last() else {
                return Ok(false);
            };
            if !is_call_of(ctx, evidence, "one_sided_limits")? {
                return Ok(false);
            }
            let NodeView::Call {
                arguments: &[l, r], ..
            } = ctx.view(evidence)?
            else {
                return Ok(false);
            };
            infinity_sign(ctx, l)? == Some(*left) && infinity_sign(ctx, r)? == Some(*right)
        }
    })
}
