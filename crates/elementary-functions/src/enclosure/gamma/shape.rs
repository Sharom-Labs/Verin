//! The removable upper incomplete gamma shape derivative at integer poles.

use super::{
    ArithmeticError, Complex, Ctx, Dyadic, Error, Run, Value, add, check, complex, decode, encode,
    exact, integer, is_real, lower, negate, norm, one, power, precision, product, quotient, real,
    scaled, slit_log, small_integer, widened,
};
use crate::enclosure::{complete_gamma::digamma_box, constants::pi_ball};

pub(crate) fn upper_shape_at_integer(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [p, Value::Integer(coordinate), z, a] = args else {
        return Err(super::invalid(
            "expected the precision, coordinate, argument and shape",
        ));
    };
    let bits = precision(Some(p))?;
    let z = decode(z)?;
    let a = decode(a)?;
    let Some(a @ -64..=0) = small_integer(&a) else {
        return Err(ArithmeticError::NotDetermined.into());
    };
    if coordinate.to_i64() != Some(2) || bits > 384 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    check(&z.real)?;
    check(&z.imaginary)?;
    let run = ctx.run();
    if let Some(value) = right_tail(&z, a, bits, run)? {
        return Ok(encode(&value));
    }
    Ok(encode(&at_integer(&z, -a, bits, run)?))
}

/// Differentiate the integration-by-parts expansion before estimating the
/// residual. Outside this right-half-plane chart, use the local pole
/// cancellation instead; do not extrapolate an asymptotic series.
fn right_tail(z: &Complex, a: i64, bits: u64, run: &Run) -> Result<Option<Complex>, Error> {
    if lower(&z.real)? < integer(32) {
        return Ok(None);
    }
    let w = bits + 32;
    let log = slit_log(z, w, run)?;
    let log_bound = norm(&log)?.add(&integer(2))?;
    let target = Dyadic::power_of_two(-(bits as i64) - 12);
    let inv = quotient(&real(1), z, w, run)?;
    let mut term = real(1);
    let mut term_slope = real(0);
    let mut sum = log.clone();
    let mut previous = None;
    for k in 0..128 {
        run.check()?;
        let factor = real(a - 1 - k);
        term_slope = product(
            &inv,
            &add(&term, &product(&factor, &term_slope, w, run)?, w)?,
            w,
            run,
        )?;
        term = product(&inv, &product(&term, &factor, w, run)?, w, run)?;
        // The normalized omitted integral I has |I| ≤ 1 since a≤0 and
        // |1+t/z|≥1. Its order derivative adds Log(1+t/z), bounded
        // by t/Re(z)+π/2 in magnitude, so |∂a I| < 2. Also account
        // for the derivative of z^(a−1) in the common leading factor.
        let error = norm(&term_slope)?.add(&norm(&term)?.multiply(&log_bound, run)?)?;
        if error <= target {
            let normalized = widened(sum, &error, is_real(z))?;
            let leading = product(
                &complex::exp(&negate(z), w, run)?,
                &power(z, &real(a - 1), w, run)?,
                w,
                run,
            )?;
            return Ok(Some(product(&leading, &normalized, w, run)?));
        }
        if previous.as_ref().is_some_and(|p| error >= *p) {
            return Ok(None);
        }
        previous = Some(error);
        sum = add(
            &sum,
            &add(&term_slope, &product(&log, &term, w, run)?, w)?,
            w,
        )?;
    }
    Ok(None)
}

fn at_integer(z: &Complex, n: i64, bits: u64, run: &Run) -> Result<Complex, Error> {
    let z_size = norm(z)?;
    // Bridge to the right-tail threshold with the convergent series.
    // The extra work bits below accommodate cancellation as exp(|z|)
    // grows, and the geometric tail still certifies the actual error.
    let Some(bound) = (0..=5).find(|&k| z_size <= Dyadic::power_of_two(k)) else {
        return Err(ArithmeticError::NotDetermined.into());
    };
    let limit = 1_i64 << bound;
    let w = bits + 28 + 2 * limit as u64;
    let log = slit_log(z, w, run)?;
    let scale = power(z, &real(-n), w, run)?;
    let scale_bound = norm(&scale)?;
    // Γ(−n+ε) has residue r = (−1)^n/n!. The linear coefficient
    // follows by expanding Γ(1+ε) and ∏(1−ε/j)^(−1).
    let log_slope = digamma_box(&real(n + 1), w, run)?.real;
    let pi = pi_ball(w, run)?;
    let unit = one();
    let mut log_curvature = pi
        .multiply(&pi, w, run)?
        .divide(&exact(integer(6)), w, run)?;
    let mut residue = exact(integer(if n % 2 == 0 { 1 } else { -1 }));
    for j in 1..=n {
        run.check()?;
        let divisor = exact(integer(j));
        let reciprocal = unit.divide(&divisor, w, run)?;
        log_curvature = log_curvature.add(&reciprocal.multiply(&reciprocal, w, run)?, w)?;
        residue = residue.divide(&divisor, w, run)?;
    }
    let log_curvature =
        Complex::real(log_curvature.add(&log_slope.multiply(&log_slope, w, run)?, w)?);
    // The k=n term of γ(−n+ε,z) is r exp(ε Log z)/ε. Its linear
    // coefficient is r Log²(z)/2; the two residues cancel identically.
    let difference = add(&log_curvature, &negate(&product(&log, &log, w, run)?), w)?;
    let half_residue = residue.divide(&exact(integer(2)), w, run)?;
    let constant = scaled(&difference, &half_residue, w, run)?;

    let mut plain = real(0);
    let mut slope = real(0);
    let mut term = real(1);
    let ratio = negate(z);
    let bound = norm(&log)?.add(&Dyadic::ONE)?.multiply_by_power_of_two(1)?;
    let tolerance = Dyadic::power_of_two(-(bits as i64) - 12);
    // In the bridge on the positive ray the actual partial is tiny.
    // Also target accuracy after scaling by exp(z) z^(1+n): this
    // removes exp(-z)/z from the series sum, independently of n.
    let scaled_tolerance = if limit == 32 && is_real(z) && lower(&z.real)? >= integer(16) {
        let exp = complex::exp(&ratio, w, run)?.real;
        let factor = exp.divide(&z.real, w, run)?;
        Some(tolerance.multiply(&lower(&factor)?, run)?)
    } else {
        None
    };
    for k in 0..=512 {
        run.check()?;
        if k > n && k >= 2 * limit {
            let tail = norm(&term)?.multiply(&bound, run)?;
            // All omitted denominators k−n are ≥1, and the exponential
            // terms contract by at least a factor two from this term on.
            if tail.multiply(&scale_bound, run)? <= tolerance
                && scaled_tolerance
                    .as_ref()
                    .is_none_or(|target| tail <= *target)
            {
                let sum = add(&product(&log, &slope, w, run)?, &negate(&plain), w)?;
                let sum = widened(sum, &tail, is_real(z))?;
                return add(&constant, &negate(&product(&scale, &sum, w, run)?), w);
            }
        }
        if k != n {
            let inv = unit.divide(&exact(integer(k - n)), w, run)?;
            // Hoist the common logarithm out of the sum. Each stream
            // still encloses its own roundoff before multiplying by Log(z).
            let weighted = scaled(&term, &inv, w, run)?;
            slope = add(&slope, &weighted, w)?;
            plain = add(&plain, &scaled(&weighted, &inv, w, run)?, w)?;
        }
        let inv = unit.divide(&exact(integer(k + 1)), w, run)?;
        term = scaled(&product(&term, &ratio, w, run)?, &inv, w, run)?;
    }
    Err(ArithmeticError::NotDetermined.into())
}
