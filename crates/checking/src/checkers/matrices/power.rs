//! The checker of `matrix_power`: at each point where the result's guards
//! hold, the result equals the input multiplied out at that point (for a
//! negative exponent, the inverse of the positive power).

use verin_kernel::{BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, Integer, Value};

use super::super::sampling::{Verdict, check_at_points};
use super::{holds, input_at, output_at};

/// The largest exponent multiplied out. The check makes one product for each
/// unit of the exponent, so a larger one (`I^(10^15)`) is left unsupported
/// rather than started.
const LARGEST_EXPONENT: i64 = 4096;

pub(crate) fn check_matrix_power(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (Some(Value::Expr(matrix)), Some(Value::Integer(exponent)), Value::Expr(result)) =
        (inputs.first(), inputs.get(1), output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    check(ctx, *matrix, exponent, *result)
}

/// The certificate's payload `[matrix, exponent, result]`.
pub(crate) fn check_payload(ctx: &Ctx<'_>, payload: &[Expr]) -> Result<EvidenceLevel, Error> {
    let [matrix, exponent, result] = payload else {
        return Ok(EvidenceLevel::Failed);
    };
    let verin_kernel::NodeView::Integer(exponent) = ctx.view(*exponent)? else {
        return Ok(EvidenceLevel::Failed);
    };
    let exponent = exponent.clone();
    check(ctx, *matrix, &exponent, *result)
}

fn check(
    ctx: &Ctx<'_>,
    matrix: Expr,
    exponent: &Integer,
    result: Expr,
) -> Result<EvidenceLevel, Error> {
    let Some(power) = exponent
        .abs()
        .to_i64()
        .filter(|&power| power <= LARGEST_EXPONENT)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let negative = exponent.is_negative();
    let roots = [matrix, result];
    let claim = || -> Result<Expr, Error> {
        let exponent = ctx.integer(exponent.clone())?;
        ctx.claim_call(BuiltinFunction::Tuple, &[matrix, exponent, result])
    };
    super::domain::check(ctx, &[matrix], result, "a matrix power")?;
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        let run = evaluator.ctx.run();
        let a = match input_at(evaluator, matrix)? {
            Ok(a) => a,
            Err(verdict) => return Ok(verdict),
        };
        let r = match output_at(evaluator, result)? {
            Ok(r) => r,
            Err(verdict) => return Ok(verdict),
        };
        if a.rows != a.columns || (r.rows, r.columns) != (a.rows, a.columns) {
            return Ok(Verdict::Fails);
        }
        let Ok(n) = usize::try_from(power) else {
            return Ok(Verdict::Skip);
        };
        Ok(holds(a.check_power(n, negative, &r, run)?))
    })?;
    super::super::finish(ctx, outcome, &roots, claim, "a matrix power")
}
