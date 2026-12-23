//! Truncated exact Taylor arithmetic at a pole, with its singular factor removed.

use verin_kernel::{Ctx, Error, Expr, Integer, Rational};

use super::{Factors, Pole, binder, one, rational};

fn integer(n: i64) -> Rational {
    Rational::from_integer(Integer::from_i64(n))
}

fn multiply(ctx: &Ctx<'_>, a: &[Rational], b: &[Rational]) -> Result<Vec<Rational>, Error> {
    let mut out = vec![Rational::ZERO; a.len()];
    for (k, q) in out.iter_mut().enumerate() {
        ctx.check()?;
        for (x, y) in a.iter().take(k + 1).zip(b[..=k].iter().rev()) {
            *q = q.add(&x.multiply(y, ctx.run())?, ctx.run())?;
        }
    }
    Ok(out)
}

/// Newton interpolation about the pole, exact for the structurally proved
/// degree. Truncate each binomial basis polynomial, not the sample data.
fn polynomial(
    ctx: &Ctx<'_>,
    lambda: Expr,
    degree: u32,
    at: &Rational,
    size: usize,
) -> Result<Option<Vec<Rational>>, Error> {
    let run = ctx.run();
    let mut samples = Vec::new();
    for k in 0..=i64::from(degree) {
        let point = ctx.rational(at.add(&integer(k), run)?)?;
        let Some(value) = rational(ctx, binder::instantiate(ctx, lambda, &[point])?)? else {
            return Ok(None);
        };
        samples.push(value);
    }
    let mut coeffs = vec![Rational::ZERO; size];
    let mut basis = coeffs.clone();
    basis[0] = one();
    for k in 0..=i64::from(degree) {
        ctx.check()?;
        for (out, coef) in coeffs.iter_mut().zip(&basis) {
            *out = out.add(&coef.multiply(&samples[0], run)?, run)?;
        }
        for i in 0..samples.len() - 1 {
            samples[i] = samples[i + 1].subtract(&samples[i], run)?;
        }
        samples.pop();
        for i in (0..size).rev() {
            let shifted = if i == 0 {
                Rational::ZERO
            } else {
                basis[i - 1].clone()
            };
            basis[i] = shifted
                .subtract(&basis[i].multiply(&integer(k), run)?, run)?
                .divide(&integer(k + 1), run)?;
        }
    }
    Ok(Some(coeffs))
}

pub(super) fn repeated(
    ctx: &Ctx<'_>,
    f: &Factors,
    at: &Rational,
    order: i64,
    poles: &mut Vec<Pole>,
) -> Result<bool, Error> {
    let Ok(size) = usize::try_from(order) else {
        return Ok(false);
    };
    if size > super::MAX_POWER as usize {
        return Ok(false);
    }
    let mut series = vec![Rational::ZERO; size];
    series[0] = f.scale.clone();
    let run = ctx.run();
    for (other, power) in &f.affine {
        if other == at {
            continue;
        }
        let offset = at.subtract(other, run)?;
        let mut part = vec![offset.power(*power, run)?];
        for k in 1..order {
            let coef = part
                .last()
                .expect("initial coefficient")
                .multiply(&integer(power - k + 1), run)?
                .divide(&integer(k).multiply(&offset, run)?, run)?;
            part.push(coef);
        }
        series = multiply(ctx, &series, &part)?;
    }
    for &(lambda, degree) in &f.numerator {
        let Some(coeffs) = polynomial(ctx, lambda, degree, at, size)? else {
            return Ok(false);
        };
        series = multiply(ctx, &series, &coeffs)?;
    }
    for (k, coefficient) in (0..order).zip(series) {
        if !coefficient.is_zero() {
            poles.push(Pole {
                at: at.clone(),
                order: order - k,
                coefficient,
            });
        }
    }
    Ok(true)
}
