//! Where a formula has a real value.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr};

use crate::build;

/// A condition that is equivalent to `e` being real, where `e` is defined:
/// `b ≥ 0` for a root of a real `b` that is the only part not known to be
/// real, `r = 0` for `ⅈ r` with a real `r`, and otherwise `e ∈ ℝ` itself.
///
/// `ⅈ r` with an `r` that depends on `variable` and on no constant is real
/// at single points at most: there the condition is `False`.
pub(super) fn condition(
    ctx: &Ctx<'_>,
    e: Expr,
    variable: Expr,
    constants: &[Expr],
    assumed: &[Expr],
) -> Result<Expr, Error> {
    if build::is_real_where(ctx, e, assumed)? {
        return build::truth(ctx, true);
    }
    if let Some(&[base, exponent]) = build::arguments_of(ctx, e, F::Power)?
        && build::is_real_where(ctx, base, assumed)?
        && let Some(exponent) = build::rational_value(ctx, exponent)?
        && !exponent.is_integer()
    {
        // (-c)^(p/q) has the phase π p/q, which is not a multiple of π.
        let allowed = build::nonnegative(ctx, base)?;
        return Ok(allowed);
    }
    if let Some(&[argument]) = build::arguments_of(ctx, e, F::Log)?
        && build::is_real_where(ctx, argument, assumed)?
    {
        return ctx.construct_builtin(F::Greater, &[argument, build::integer(ctx, 0)?]);
    }
    if let Some(terms) = build::arguments_of(ctx, e, F::Add)? {
        let mut others = Vec::new();
        for &term in terms {
            if !build::is_real_where(ctx, term, assumed)? {
                others.push(term);
            }
        }
        if let [only] = others.as_slice() {
            return condition(ctx, *only, variable, constants, assumed);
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
            return condition(ctx, *only, variable, constants, assumed);
        }
        let unit = build::imaginary_unit(ctx)?;
        if factors.contains(&unit) {
            let rest: Vec<Expr> = factors.iter().copied().filter(|f| *f != unit).collect();
            let rest = build::multiply(ctx, &rest)?;
            if build::is_real_where(ctx, rest, assumed)? {
                let mut is_free = false;
                for &constant in constants {
                    is_free = is_free || build::mentions(ctx, rest, constant)?;
                }
                if !is_free && build::mentions(ctx, rest, variable)? {
                    return build::truth(ctx, false);
                }
                return build::equal(ctx, rest, build::integer(ctx, 0)?);
            }
        }
    }
    let reals = build::call(ctx, "Reals", &[])?;
    ctx.construct_builtin(F::Element, &[e, reals])
}
