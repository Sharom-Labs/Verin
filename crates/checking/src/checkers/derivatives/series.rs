//! The `taylor_coefficients` checker of `series_expansion`: a Taylor
//! expansion's coefficients are the input's Taylor coefficients at the
//! point, `c_k = f⁽ᵏ⁾(a)/k!`, computed independently by the jets of
//! [`super::taylor`] (forward-mode Taylor arithmetic on the input, exact in
//! complex rationals, boxes where exact stops), which share no code with
//! the series engine's recurrences.
//!
//! Parameters (symbols other than the variable) are sampled; the variable
//! is set to the point's value at each sample. With no parameters and an
//! exact evaluation, every coefficient below the remainder agreeing proves
//! the claim (Taylor's theorem at a point where the input is analytic, which
//! the jets establish: they are undefined at singular points and on branch
//! cuts): `cedar_proved`. With parameters, agreement at sample points is
//! `numerically_checked`. A point where the result's guards fail, or the
//! input's jet is undefined, says nothing.
//!
//! First attempt an exact sparse Laurent/Puiseux jet with polynomial
//! log and parameter coefficients. The numerical path below remains a
//! fallback for ordinary Taylor claims outside that algebra.
mod exact;
mod jet;
pub use exact::{Leading, exact_leading};
pub(crate) use exact::{Path, expansion, log_scalar};

use std::collections::HashMap;

use cedar_kernel::{
    Ctx, Error, EvidenceLevel, Expr, Integer, NodeView, StandardDomain, Truth, Value,
};

use super::super::Checks;
use super::super::evaluate::{Evaluation, Evaluator};
use super::super::points::symbols;
use super::super::sampling::{Verdict, check_at_points};
use super::super::{agrees, finish, split_guards};
use super::taylor::Taylor;

/// The checker's name, as the declarations spell it.
pub const TAYLOR_COEFFICIENTS: &str = "taylor_coefficients";
/// A series expansion: payload `[expression, variable, at, up_to, side,
/// result]` (version 1).
pub const SERIES_EXPANSION: &str = "series_expansion";

pub(crate) const CHECKS: Checks = Checks {
    operations: &[("series_expansion", TAYLOR_COEFFICIENTS, Some(check_series))],
    certificates: &[(
        SERIES_EXPANSION,
        Some(|ctx, c| check_series_payload(ctx, &c.payload, c.claim)),
    )],
};

/// The longest expansion checked (coefficients beyond are not checked).
const LARGEST_ORDER: i64 = 64;

/// A Taylor claim read from a series value.
struct Claim {
    variable: Expr,
    point: Expr,
    /// The coefficients of `t⁰ .. t^(order-1)`.
    coefficients: Vec<Expr>,
}

fn rational(ctx: &Ctx<'_>, e: Expr) -> Option<(i64, i64)> {
    match ctx.view(e).ok()? {
        NodeView::Integer(n) => Some((n.to_i64()?, 1)),
        NodeView::Rational(q) => Some((q.numerator().to_i64()?, q.denominator().to_i64()?)),
        _ => None,
    }
}

/// The Taylor claim of a series value expanded in powers of `x - a`, or
/// `None` when it is not one (Laurent, Puiseux, log terms, one-sided on
/// the left or at infinity).
fn read(ctx: &Ctx<'_>, series: Expr, variable: Expr) -> Result<Option<Claim>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(series)?
    else {
        return Ok(None);
    };
    if ctx.registry().function(SERIES_EXPANSION_HEAD) != Some(function) {
        return Ok(None);
    }
    let [x, a, side, start, order, logs, stored @ ..] = arguments else {
        return Ok(None);
    };
    if *x != variable {
        return Ok(None);
    }
    let (Some((side, 1)), Some((sn, sd)), Some((on, od)), Some((0, 1))) = (
        rational(ctx, *side),
        rational(ctx, *start),
        rational(ctx, *order),
        rational(ctx, *logs),
    ) else {
        return Ok(None);
    };
    // Powers of x - a only (both sides, or the right side).
    if !(side == 0 || side == 1) || sd != 1 || od != 1 || sn < 0 || on < sn || on > LARGEST_ORDER {
        return Ok(None);
    }
    let count = stored.len() as i64;
    if count > 0 && (on - sn) != count {
        // A step other than 1: a Puiseux series.
        return Ok(None);
    }
    let zero = ctx.integer(Integer::ZERO)?;
    let mut coefficients = vec![zero; on.max(0) as usize];
    for (i, &c) in stored.iter().enumerate() {
        coefficients[(sn + i as i64) as usize] = c;
    }
    Ok(Some(Claim {
        variable,
        point: *a,
        coefficients,
    }))
}

/// The head's name, as `cedar-calculus` registers it.
const SERIES_EXPANSION_HEAD: &str = "truncated_series";

pub(crate) fn check_series(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (
        [
            Value::Expr(expression),
            Value::Expr(variable),
            at,
            Value::Expr(up),
            Value::Text(side),
        ],
        Value::Expr(result),
    ) = (inputs, output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let at = match at {
        Value::Expr(a) => *a,
        _ => ctx.integer(Integer::ZERO)?,
    };
    let side = ctx.integer(Integer::from_i64(match side.as_str() {
        "left" => -1,
        "right" => 1,
        "both" => 0,
        _ => return Ok(EvidenceLevel::Failed),
    }))?;
    check_claim(
        ctx,
        [*expression, *variable, at, *up, side, *result],
        || super::statement(ctx, inputs, output),
    )
}

/// Checks a `series_expansion` certificate's payload.
pub(crate) fn check_series_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
    statement: Expr,
) -> Result<EvidenceLevel, Error> {
    let Ok(fields) = <[Expr; 6]>::try_from(payload) else {
        return Ok(EvidenceLevel::Failed);
    };
    if !matches!(ctx.view(statement)?,NodeView::Call{function,arguments} if function==cedar_kernel::BuiltinFunction::Tuple.id() && arguments==payload)
    {
        return Ok(EvidenceLevel::Failed);
    }
    check_claim(ctx, fields, || Ok(statement))
}

fn check_claim(
    ctx: &Ctx<'_>,
    fields: [Expr; 6],
    statement: impl FnOnce() -> Result<Expr, Error>,
) -> Result<EvidenceLevel, Error> {
    let [expression, variable, at, up, side, result] = fields;
    let NodeView::Symbol(variable_id) = ctx.view(variable)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let (value, guards) = split_guards(ctx, result)?;
    if guards.is_empty()
        && let Some(s) = expansion(ctx, &fields)?
        && let Some(ok) = exact::optional(exact::verify(ctx, expression, &s))?
    {
        if ok {
            return Ok(EvidenceLevel::CedarProved);
        }
        return Err(super::super::sampling::refuted(
            ctx,
            statement()?,
            &HashMap::new(),
            &[],
            "a series expansion",
        )?);
    }
    let NodeView::Call {
        arguments: [_, a, dir, _, order, ..],
        ..
    } = ctx.view(value)?
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Some(bound) = crate::checkers::roots::reading::number(ctx, up)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if *a != at
        || *dir != side
        || crate::checkers::roots::reading::number(ctx, *order)?
            .is_none_or(|n| n <= bound || n.signum() <= 0)
    {
        return Ok(EvidenceLevel::Unsupported);
    }
    let Some(claim) = read(ctx, value, variable)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    for &c in &claim.coefficients {
        if mentions(ctx, c, variable)? {
            return Ok(EvidenceLevel::Unsupported);
        }
    }
    // The parameters: every symbol but the variable, of the input, the
    // point, the coefficients, and the guards.
    let mut roots = vec![expression, claim.point];
    roots.extend_from_slice(&claim.coefficients);
    roots.extend_from_slice(guards);
    let parameters: Vec<Expr> = symbols(ctx, &roots)?
        .into_iter()
        .filter(|&(id, _)| id != variable_id)
        .map(|(_, e)| e)
        .collect();
    let mut sampled = vec![claim.point];
    sampled.extend_from_slice(&parameters);
    let real = ctx
        .facts(variable)?
        .domain
        .standard
        .contains(StandardDomain::REALS);
    let order = claim.coefficients.len().saturating_sub(1);
    let outcome = check_at_points(ctx, &sampled, |evaluator| {
        if !guards.is_empty() {
            match evaluator.all(guards)? {
                Truth::True => {}
                _ => return Ok(Verdict::Skip),
            }
        }
        let Evaluation::Value(at) = evaluator.value(claim.point)? else {
            return Ok(Verdict::Skip);
        };
        let mut point: HashMap<_, _> = evaluator.point().clone();
        point.insert(variable_id, at);
        let mut inner = Evaluator::new(ctx, &point, evaluator.box_setting(), evaluator.seed);
        let mut taylor = Taylor::new(claim.variable, order, real);
        let jet = taylor.coefficients(&mut inner, expression)?;
        if inner.needed_boxes() {
            evaluator.note_needed_boxes();
        }
        let mut combined = Verdict::Holds;
        for (expected, &claimed) in jet.iter().zip(&claim.coefficients) {
            let verdict = agrees(&mut inner, expected, claimed)?;
            combined = match (combined, verdict) {
                (_, Verdict::Fails) => return Ok(Verdict::Fails),
                (Verdict::Skip, _) | (_, Verdict::Skip) => Verdict::Skip,
                (Verdict::Undecided, _) | (_, Verdict::Undecided) => Verdict::Undecided,
                (Verdict::HoldsApproximately, _) | (_, Verdict::HoldsApproximately) => {
                    Verdict::HoldsApproximately
                }
                _ => Verdict::Holds,
            };
        }
        Ok(combined)
    })?;
    finish(ctx, outcome, &roots, statement, "a series expansion")
}

fn mentions(ctx: &Ctx<'_>, e: Expr, variable: Expr) -> Result<bool, Error> {
    let NodeView::Symbol(id) = ctx.view(variable)? else {
        return Ok(false);
    };
    Ok(symbols(ctx, &[e])?.iter().any(|&(found, _)| found == id))
}
