//! Where a formula has a real value.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr};

use crate::build;

/// A condition that is equivalent to `e` being real, where `e` is defined:
/// `b ≥ 0` for a root of a real `b` that is the only part not known to be
/// real, and otherwise `e ∈ ℝ` itself.
pub(super) fn condition(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    if build::is_real(ctx, e)? {
        return build::truth(ctx, true);
    }
    if let Some(&[base, exponent]) = build::arguments_of(ctx, e, F::Power)?
        && build::is_real(ctx, base)?
        && let Some(exponent) = build::rational_value(ctx, exponent)?
        && !exponent.is_integer()
    {
        // (-c)^(p/q) has the phase π p/q, which is not a multiple of π.
        let allowed = build::nonnegative(ctx, base)?;
        return Ok(allowed);
    }
    if let Some(terms) = build::arguments_of(ctx, e, F::Add)? {
        let mut others = Vec::new();
        for &term in terms {
            if !build::is_real(ctx, term)? {
                others.push(term);
            }
        }
        if let [only] = others.as_slice() {
            return condition(ctx, *only);
        }
    }
    if let Some(factors) = build::arguments_of(ctx, e, F::Multiply)? {
        // Only a number is known to be nonzero, so that the product is real
        // exactly where the other factor is.
        let (mut numbers, mut others) = (0, Vec::new());
        for &factor in factors {
            match build::rational_value(ctx, factor)? {
                Some(value) if !value.is_zero() => numbers += 1,
                _ => others.push(factor),
            }
        }
        if numbers > 0
            && let [only] = others.as_slice()
        {
            return condition(ctx, *only);
        }
    }
    let reals = build::call(ctx, "Reals", &[])?;
    ctx.construct_builtin(F::Element, &[e, reals])
}
