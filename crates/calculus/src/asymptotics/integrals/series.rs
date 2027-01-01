//! Truncated power series over the rationals, as vectors of coefficients.

use verin_kernel::{Ctx, Error, Rational};

use crate::asymptotics::constants::whole;

pub(super) fn one(length: usize) -> Vec<Rational> {
    let mut series = vec![Rational::ZERO; length];
    if let Some(first) = series.first_mut() {
        *first = Rational::ONE;
    }
    series
}

pub(super) fn product(
    ctx: &Ctx<'_>,
    a: &[Rational],
    b: &[Rational],
    length: usize,
) -> Result<Vec<Rational>, Error> {
    let run = ctx.run();
    let mut result = vec![Rational::ZERO; length];
    for (i, x) in a.iter().enumerate().take(length) {
        ctx.check()?;
        if x.is_zero() {
            continue;
        }
        for (j, y) in b.iter().enumerate().take(length - i) {
            if !y.is_zero() {
                result[i + j] = result[i + j].add(&x.multiply(y, run)?, run)?;
            }
        }
    }
    Ok(result)
}

/// `a/b` for a `b` with a nonzero constant term.
pub(super) fn quotient(
    ctx: &Ctx<'_>,
    a: &[Rational],
    b: &[Rational],
    length: usize,
) -> Result<Vec<Rational>, Error> {
    let run = ctx.run();
    let zero = Rational::ZERO;
    let mut result: Vec<Rational> = Vec::with_capacity(length);
    for n in 0..length {
        ctx.check()?;
        let mut value = a.get(n).unwrap_or(&zero).clone();
        for (j, known) in result.iter().enumerate() {
            if let Some(y) = b.get(n - j) {
                value = value.subtract(&known.multiply(y, run)?, run)?;
            }
        }
        result.push(value.divide(&b[0], run)?);
    }
    Ok(result)
}

/// `a^exponent` for an `a` with constant term 1, by J. C. P. Miller's
/// recurrence (D. E. Knuth, *The Art of Computer Programming*, volume 2,
/// 4.7, equation 9).
pub(super) fn power(
    ctx: &Ctx<'_>,
    a: &[Rational],
    exponent: &Rational,
    length: usize,
) -> Result<Vec<Rational>, Error> {
    let run = ctx.run();
    let mut result = one(length);
    for n in 1..length {
        ctx.check()?;
        let mut total = Rational::ZERO;
        for j in 1..=n {
            let Some(x) = a.get(j).filter(|x| !x.is_zero()) else {
                continue;
            };
            // (exponent·j - (n - j))·aⱼ·bₙ₋ⱼ
            let weight = exponent
                .multiply(&whole(j as i64), run)?
                .subtract(&whole((n - j) as i64), run)?;
            let part = weight.multiply(x, run)?.multiply(&result[n - j], run)?;
            total = total.add(&part, run)?;
        }
        result[n] = total.divide(&whole(n as i64), run)?;
    }
    Ok(result)
}
