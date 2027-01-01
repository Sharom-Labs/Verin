//! The checker of `is_nilpotent`: at each point where the input is
//! defined, the condition holds exactly when the matrix's `n`-th power is
//! zero there.

use verin_kernel::{BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, Truth, Value};

use super::super::sampling::{Verdict, check_at_points};
use super::{holds, input_at};

pub(crate) fn check_is_nilpotent(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (Some(Value::Expr(matrix)), Value::Expr(result)) = (inputs.first(), output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    check(ctx, *matrix, *result)
}

pub(crate) fn check(ctx: &Ctx<'_>, matrix: Expr, condition: Expr) -> Result<EvidenceLevel, Error> {
    let roots = [matrix, condition];
    let claim = || ctx.claim_call(BuiltinFunction::Tuple, &roots);
    super::domain::check(ctx, &[matrix], condition, "nilpotency")?;
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        let run = evaluator.ctx.run();
        let a = match input_at(evaluator, matrix)? {
            Ok(a) => a,
            Err(verdict) => return Ok(verdict),
        };
        if a.rows != a.columns {
            return Ok(Verdict::Fails);
        }
        let claimed = match evaluator.truth(condition)? {
            Truth::True => true,
            Truth::False => false,
            Truth::Unknown | Truth::UnknownWith(_) => return Ok(Verdict::Skip),
        };
        let power = a.power(a.rows, run)?;
        Ok(holds(claimed == power.is_zero()))
    })?;
    super::super::finish(ctx, outcome, &roots, claim, "nilpotency")
}
