//! Nonpositive real bases: `(-y)^a = y^a (-1)^a` for real `y ≥ 0` on the
//! principal branch (`arg(-y) = π`), so the power of -1 can reduce.

use cedar_arithmetic::Integer;
use cedar_kernel::{Construction, Error, Expr, RuleOutcome};

use crate::facts;

/// `base^exponent → magnitude^exponent · (-1)^exponent`, where the caller
/// has proved `base = -magnitude` with `magnitude` a nonnegative real.
/// Both sides are defined exactly together (`-1` never vanishes).
pub fn split(
    construction: &mut Construction<'_, '_>,
    base: Expr,
    magnitude: Expr,
    exponent: Expr,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    construction.cite("Cedar.Rules.negativeBase");
    if !facts::nonzero(ctx.facts(base)?.bits) {
        construction.cite("Cedar.Rules.negativeBaseDomain");
    }
    let minus_one = ctx.integer(Integer::from_i64(-1))?;
    let sign = ctx.power(minus_one, exponent)?;
    Ok(RuleOutcome::Replace(
        ctx.multiply(ctx.power(magnitude, exponent)?, sign)?,
    ))
}
