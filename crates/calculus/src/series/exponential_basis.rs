//! Dense rational recurrences in the exponential generating basis x^k/k!.
//! If the argument has integral Taylor derivatives, the exponential does
//! too. Division preserves this lattice when the constant divisor is a
//! unit. Binomial convolution then needs no gcd or rational normalization
//! until converting the final coefficients back to the ordinary basis.

use verin_kernel::{Ctx, Error, Integer, Rational};

use super::coefficient::Coefficient;
use super::truncated::{Bound, EXACT, Series};

pub(super) const MIN_LENGTH: usize = 32;

pub(super) fn exp(ctx: &Ctx<'_>, w: &Series, n: usize) -> Result<Option<Vec<Coefficient>>, Error> {
    if n < MIN_LENGTH || w.coefficients.len() < MIN_LENGTH / 2 || !plain(w) {
        return Ok(None);
    }
    let Some(weights) = scale_input(ctx, w, n)? else {
        return Ok(None);
    };
    // E′ = W′ E, with coefficient binom(k − 1, j − 1) in degree k − 1.
    let mut values = vec![Integer::ONE];
    let mut binomial = vec![Integer::ONE];
    for k in 1..n {
        ctx.check()?;
        let mut total = Integer::ZERO;
        for (j, w) in weights.iter().take(k + 1).enumerate().skip(1) {
            accumulate(ctx, &mut total, w, &values[k - j], &binomial[j - 1])?;
        }
        values.push(total);
        next_row(&mut binomial, weights.len().saturating_sub(1));
    }
    Ok(Some(ordinary(ctx, values, n)?))
}

/// The coupled derivative equations have integral factorial coefficients:
/// S′ = W′C and C′ = ±W′S. Convert only the final values back to Q.
pub(super) fn sine_cosine(
    ctx: &Ctx<'_>,
    w: &Series,
    n: usize,
    hyperbolic: bool,
) -> Result<Option<[Vec<Coefficient>; 2]>, Error> {
    if n < MIN_LENGTH || w.coefficients.len() < MIN_LENGTH / 2 || !plain(w) {
        return Ok(None);
    }
    let Some(weights) = scale_input(ctx, w, n)? else {
        return Ok(None);
    };
    let mut sine = Vec::with_capacity(n);
    let mut cosine = Vec::with_capacity(n);
    sine.push(Integer::ZERO);
    cosine.push(Integer::ONE);
    let mut binomial = vec![Integer::ONE];
    for k in 1..n {
        ctx.check()?;
        let mut s = Integer::ZERO;
        let mut c = Integer::ZERO;
        for (j, w) in weights.iter().take(k + 1).enumerate().skip(1) {
            accumulate(ctx, &mut s, w, &cosine[k - j], &binomial[j - 1])?;
            accumulate(ctx, &mut c, w, &sine[k - j], &binomial[j - 1])?;
        }
        sine.push(s);
        cosine.push(if hyperbolic { c } else { c.negate() });
        next_row(&mut binomial, weights.len().saturating_sub(1));
    }
    Ok(Some([ordinary(ctx, sine, n)?, ordinary(ctx, cosine, n)?]))
}

/// Integrate `(1 + w)' / (1 + w)` in the factorial basis. A unit
/// constant means every derivative of the result is integral whenever
/// the corresponding derivatives of `w` are integral.
pub(super) fn log_one_plus(
    ctx: &Ctx<'_>,
    w: &Series,
    n: usize,
) -> Result<Option<Vec<Coefficient>>, Error> {
    if n < MIN_LENGTH || w.coefficients.len() < MIN_LENGTH / 2 || !plain(w) {
        return Ok(None);
    }
    // The rational recurrence is already cheap for a short or sparse
    // argument, even if its truncated representation is padded with zeros.
    const MIN_NONZERO: usize = 8;
    let known = n.saturating_sub(w.start as usize);
    if w.coefficients
        .iter()
        .take(known)
        .filter(|c| !c.is_zero())
        .nth(MIN_NONZERO - 1)
        .is_none()
    {
        return Ok(None);
    }
    let Some(weights) = scale_input(ctx, w, n)? else {
        return Ok(None);
    };
    let derivative = (1..n).map(|k| weights.get(k).cloned().unwrap_or(Integer::ZERO));
    let derivatives = divide_unit(ctx, derivative, &weights, false)?;
    let values = std::iter::once(Integer::ZERO).chain(derivatives);
    Ok(Some(ordinary(ctx, values, n)?))
}

/// Direct series division instead of a separate reciprocal and product.
/// With `A`, `B`, `Q` the factorial-scaled coefficients, solve
/// `B₀ Qₖ = Aₖ − Σⱼ₌₁ᵏ binom(k,j) Bⱼ Qₖ₋ⱼ`.
pub(super) fn quotient(
    ctx: &Ctx<'_>,
    a: &Series,
    b: &Series,
    bound: Bound,
) -> Result<Option<Series>, Error> {
    if a.denominator != b.denominator
        || a.start < 0
        || b.start != 0
        || a.coefficients.is_empty()
        || b.coefficients.len() < MIN_LENGTH / 2
        || !plain(a)
        || !plain(b)
    {
        return Ok(None);
    }
    let Coefficient::Rational(unit) = &b.coefficients[0] else {
        return Ok(None);
    };
    let negative = match (unit.numerator().to_i64(), unit.is_integer()) {
        (Some(1), true) => false,
        (Some(-1), true) => true,
        _ => return Ok(None),
    };
    // The product of the numerator with the reciprocal is limited by
    // either its own remainder or the divisor's shifted by the valuation.
    let available = if b.is_exact() {
        EXACT
    } else {
        b.order + a.start
    };
    let order = bound.units(a.denominator).min(a.order).min(available);
    if order - a.start < MIN_LENGTH as i64 {
        return Ok(None);
    }
    let n = order as usize;
    let Some(mut source) = scale_input(ctx, a, n)? else {
        return Ok(None);
    };
    // At k >= b.order, unknown coefficients of b can only meet zeros
    // below a.start, so no missing coefficient participates.
    let Some(divisor) = scale_input(ctx, b, n - a.start as usize)? else {
        return Ok(None);
    };
    source.resize(n, Integer::ZERO);
    let values = divide_unit(ctx, source.into_iter(), &divisor, negative)?;
    Ok(Some(
        Series {
            denominator: a.denominator,
            start: 0,
            coefficients: ordinary(ctx, values, n)?,
            order,
            logs: 0,
            coefficient_logs: 0,
        }
        .normalized(),
    ))
}

/// Solve `B Q = A`, given the factorial-scaled derivatives of `A` and
/// the nonconstant derivatives of `B`. Its constant is +1 or -1.
fn divide_unit(
    ctx: &Ctx<'_>,
    source: impl ExactSizeIterator<Item = Integer>,
    divisor: &[Integer],
    negative: bool,
) -> Result<Vec<Integer>, Error> {
    let mut values = Vec::with_capacity(source.len());
    let mut binomial = vec![Integer::ONE];
    for (k, rhs) in source.enumerate() {
        ctx.check()?;
        let mut total = Integer::ZERO;
        for (j, b) in divisor.iter().take(k + 1).enumerate().skip(1) {
            accumulate(ctx, &mut total, b, &values[k - j], &binomial[j])?;
        }
        let coefficient = rhs.subtract(&total);
        values.push(if negative {
            coefficient.negate()
        } else {
            coefficient
        });
        next_row(&mut binomial, divisor.len());
    }
    Ok(values)
}

fn plain(a: &Series) -> bool {
    a.logs == 0 && a.coefficient_logs == 0 && a.start >= 0
}

fn scale_input(ctx: &Ctx<'_>, a: &Series, n: usize) -> Result<Option<Vec<Integer>>, Error> {
    let start = a.start as usize;
    let len = n.min(start + a.coefficients.len());
    let mut values = Vec::with_capacity(len);
    let mut factorial = Integer::ONE;
    for k in 0..len {
        ctx.check()?;
        if k > 1 {
            factorial = factorial.multiply(&Integer::from_i64(k as i64), ctx.run())?;
        }
        let Some(c) = k.checked_sub(start).and_then(|i| a.coefficients.get(i)) else {
            values.push(Integer::ZERO);
            continue;
        };
        let Coefficient::Rational(c) = c else {
            return Ok(None);
        };
        values.push(if c.is_zero() {
            Integer::ZERO
        } else {
            let (factor, rem) = factorial.divide_floor(c.denominator(), ctx.run())?;
            if !rem.is_zero() {
                return Ok(None);
            }
            factor.multiply(c.numerator(), ctx.run())?
        });
    }
    Ok(Some(values))
}

fn ordinary(
    ctx: &Ctx<'_>,
    values: impl IntoIterator<Item = Integer>,
    n: usize,
) -> Result<Vec<Coefficient>, Error> {
    let mut factorial = Integer::ONE;
    let mut coefficients = Vec::with_capacity(n);
    for (k, value) in values.into_iter().enumerate() {
        if k > 1 {
            factorial = factorial.multiply(&Integer::from_i64(k as i64), ctx.run())?;
        }
        coefficients.push(Coefficient::Rational(Rational::new(
            value,
            factorial.clone(),
            ctx.run(),
        )?));
    }
    Ok(coefficients)
}

fn next_row(row: &mut Vec<Integer>, limit: usize) {
    for j in (1..row.len()).rev() {
        row[j] = row[j].add(&row[j - 1]);
    }
    if row.len() < limit {
        row.push(Integer::ONE);
    }
}

fn accumulate(
    ctx: &Ctx<'_>,
    out: &mut Integer,
    left: &Integer,
    right: &Integer,
    binomial: &Integer,
) -> Result<(), Error> {
    if !left.is_zero() && !right.is_zero() {
        let term = right.multiply(binomial, ctx.run())?;
        *out = match left.to_i64() {
            Some(1) => out.add(&term),
            Some(-1) => out.subtract(&term),
            _ => out.add(&term.multiply(left, ctx.run())?),
        };
    }
    Ok(())
}
