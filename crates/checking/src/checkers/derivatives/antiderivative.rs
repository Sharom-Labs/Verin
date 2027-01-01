//! The checker of `integrate`: the result `F` is an antiderivative of the
//! integrand `f`. Where `f` is defined, `F`'s guards hold, and `F` is
//! differentiable, `F′ = f`.
//!
//! - **Exactly** by the same extracted first-derivative verdict used for
//!   `derivative`, with the proposed primitive as source. No engine calls.
//! - **At sample points** otherwise: `F′` from forward-mode Taylor
//!   arithmetic on `F` (never from the symbolic derivative), compared
//!   with `f` exactly or by boxes. A point where `f` is undefined says
//!   nothing (`F` may extend continuously), as does one where `F` is not
//!   differentiable.

use verin_kernel::{Ctx, Error, EvidenceLevel, Expr, NodeView, StandardDomain, Value};

use super::super::compare::{Agreement, agreement};
use super::super::evaluate::Evaluation;
use super::super::finish;
use super::super::polynomial::avoids_identically_zero_poles;
use super::super::sampling::{Verdict, check_at_points};
use super::taylor::Taylor;

/// An antiderivative: payload `[integrand, variable, result]` (version 1).
pub const ANTIDERIVATIVE: &str = "antiderivative";

pub(crate) const CHECKS: super::super::Checks = super::super::Checks {
    verified: true,
    operations: &[("integrate", super::TAYLOR_AT_POINTS, Some(check_integrate))],
    certificates: &[(
        ANTIDERIVATIVE,
        Some(|ctx, c| check_antiderivative_payload(ctx, &c.payload, c.claim)),
    )],
};

/// Products of terms in the exact comparison of a candidate: about 10 ms.
const MOST_CANDIDATE_WORK: f64 = 1e6;

pub(crate) fn check_integrate(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    if inputs.get(3).is_some_and(|over| *over != Value::Nothing) {
        // A definite value is not a primitive. This checker cannot
        // certify a continuity argument or an improper endpoint limit.
        return Ok(EvidenceLevel::Unsupported);
    }
    let (Some(Value::Expr(integrand)), Some(Value::Expr(variable)), Value::Expr(result)) =
        (inputs.first(), inputs.get(1), output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    // A search that tries a candidate marks the call: it needs an answer soon,
    // and the exact comparison of a large one can take minutes.
    let candidate = matches!(inputs.get(4), Some(Value::Text(mark)) if &**mark == "candidate");
    let most_work = candidate.then_some(MOST_CANDIDATE_WORK);
    check(ctx, *integrand, *variable, *result, most_work, || {
        super::statement(ctx, inputs, output)
    })
}

pub(crate) fn check_antiderivative_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
    statement: Expr,
) -> Result<EvidenceLevel, Error> {
    let (&[integrand, variable, result], 3 | 4) =
        (payload.get(..3).unwrap_or_default(), payload.len())
    else {
        return Ok(EvidenceLevel::Failed);
    };
    check(ctx, integrand, variable, result, None, || Ok(statement))
}

fn check(
    ctx: &Ctx<'_>,
    integrand: Expr,
    variable: Expr,
    result: Expr,
    most_work: Option<f64>,
    statement: impl FnOnce() -> Result<Expr, Error>,
) -> Result<EvidenceLevel, Error> {
    if !matches!(
        ctx.view(variable)?,
        NodeView::Symbol(_) | NodeView::Apply { .. }
    ) {
        return Ok(EvidenceLevel::Unsupported);
    }
    let real = ctx
        .facts(variable)?
        .domain
        .standard
        .contains(StandardDomain::REALS);
    if !avoids_identically_zero_poles(ctx, result)?
        || !avoids_identically_zero_poles(ctx, integrand)?
    {
        return Ok(EvidenceLevel::Unsupported);
    }
    if super::derivative::exact_within(
        super::ExactClaim::Primitive,
        ctx,
        result,
        variable,
        integrand,
        most_work,
    )? {
        return Ok(EvidenceLevel::VerinProved);
    }
    let roots = [integrand, variable, result];
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        let mut taylor = Taylor::new(variable, 1, real);
        let expected = taylor.derivative(evaluator, result)?;
        match expected {
            Evaluation::Undecided => return Ok(Verdict::Undecided),
            ref value if !value.is_value() => return Ok(Verdict::Skip),
            _ => {}
        }
        let actual = match evaluator.value(integrand)? {
            Evaluation::Undecided => return Ok(Verdict::Undecided),
            value if !value.is_value() => return Ok(Verdict::Skip),
            value => value,
        };
        let (precision, run) = (evaluator.precision(), evaluator.ctx.run());
        Ok(match agreement(&expected, &actual, precision, run)? {
            Agreement::Equal => Verdict::Holds,
            Agreement::Consistent => Verdict::HoldsApproximately,
            Agreement::Different => Verdict::Fails,
            Agreement::Undecided => Verdict::Undecided,
        })
    })?;
    finish(ctx, outcome, &roots, statement, "an antiderivative").map(super::super::sampled_evidence)
}
