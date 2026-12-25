//! The guaranteed box of a root node at a requested precision: the
//! isolating interval or box refined below `2^-precision`, rounded outward
//! to dyadic midpoint and radius.

use verin_kernel::{Ctx, Error, Integer, NodeView, Rational, Value};
use verin_polynomials::RootLocation;

use crate::function::root_parts;
use crate::{invalid, polynomial_error};

/// Precision bounds, as for the `"enclosure"` property.
const MAXIMUM_PRECISION: i64 = 100_000;

pub(crate) fn enclosure(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Integer(precision), Value::Expr(call)] = arguments else {
        return Err(invalid("enclosure", "expected a precision and a root"));
    };
    let precision = precision
        .to_i64()
        .filter(|value| (1..=MAXIMUM_PRECISION).contains(value))
        .ok_or_else(|| invalid("precision", "the precision must be 1 to 100,000 bits"))?
        as u64;
    let NodeView::Call { arguments, .. } = ctx.view(*call)? else {
        return Err(invalid("enclosure", "expected a call of root"));
    };
    let parts = root_parts(ctx, arguments)?;
    let run = ctx.run();
    let mut out = Vec::with_capacity(8);
    match parts.location {
        Some(RootLocation::Real(interval)) => {
            let refined = parts
                .polynomial
                .refine_real_root(&interval, precision + 1, run)
                .map_err(polynomial_error)?;
            encode(ctx, &refined.lower, &refined.upper, precision, &mut out)?;
            encode(ctx, &Rational::ZERO, &Rational::ZERO, precision, &mut out)?;
        }
        Some(RootLocation::Complex(area)) => {
            let refined = parts
                .polynomial
                .refine_complex_root(&area, precision + 1, run)
                .map_err(polynomial_error)?;
            // For an even real polynomial the reflection across the
            // imaginary axis is another root. If its refined box lies in
            // the original one-root box, uniqueness fixes the root under
            // that reflection; the real part is exactly zero.
            let on_axis = refined.real_lower.signum() <= 0
                && refined.real_upper.signum() >= 0
                && area.real_lower < refined.real_upper.negate()
                && refined.real_lower.negate() < area.real_upper
                && parts
                    .polynomial
                    .coefficients()
                    .iter()
                    .skip(1)
                    .step_by(2)
                    .all(Integer::is_zero);
            let (lower, upper) = if on_axis {
                (&Rational::ZERO, &Rational::ZERO)
            } else {
                (&refined.real_lower, &refined.real_upper)
            };
            encode(ctx, lower, upper, precision, &mut out)?;
            encode(
                ctx,
                &refined.imaginary_lower,
                &refined.imaginary_upper,
                precision,
                &mut out,
            )?;
        }
        None => return Err(invalid("index", "the root index is out of range")),
    }
    Ok(Value::List(out))
}

/// A ball `midpoint ± radius` (dyadic, exponent `-(precision + 2)`)
/// containing `[lower, upper]`.
fn encode(
    ctx: &Ctx<'_>,
    lower: &Rational,
    upper: &Rational,
    precision: u64,
    out: &mut Vec<Value>,
) -> Result<(), Error> {
    let run = ctx.run();
    let bits = precision + 2;
    if lower.is_zero() && upper.is_zero() {
        // The imaginary part of a real root: exactly zero.
        for _ in 0..4 {
            out.push(Value::Integer(Integer::ZERO));
        }
        return Ok(());
    }
    let scale = Integer::ONE.shift_left(bits);
    // Scaled endpoints, rounded outward.
    let low = lower
        .numerator()
        .multiply(&scale, run)?
        .divide_floor(lower.denominator(), run)?
        .0;
    let high = upper
        .numerator()
        .multiply(&scale, run)?
        .divide_floor(upper.denominator(), run)?
        .0
        .add(&Integer::ONE);
    let middle = low.add(&high).divide_floor(&Integer::from_i64(2), run)?.0;
    let radius = high.subtract(&middle).max(middle.subtract(&low));
    let exponent = Integer::from_i64(-(bits as i64));
    out.push(Value::Integer(middle));
    out.push(Value::Integer(exponent.clone()));
    out.push(Value::Integer(radius));
    out.push(Value::Integer(exponent));
    Ok(())
}
