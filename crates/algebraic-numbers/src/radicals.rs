//! Roots with a canonical radical form fold to it, so each value has one
//! form: degree 1 (a rational), degree 2 (the quadratic formula), and
//! binomials `a x^n + b` (`|b/a|^(1/n)` times a power of `-1`).

use cedar_kernel::{Ctx, Error, Expr, Integer, Rational};
use cedar_polynomials::IntegerPolynomial;

/// The radical form of root `index` of the irreducible `polynomial`, if it
/// has one.
pub(crate) fn fold(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
    index: usize,
) -> Result<Option<Expr>, Error> {
    let run = ctx.run();
    let c = polynomial.coefficients();
    let degree = c.len() - 1;
    if degree == 1 {
        let value = Rational::new(c[0].negate(), c[1].clone(), run)?;
        return Ok(Some(number(ctx, &value)?));
    }
    if degree == 2 {
        return quadratic(ctx, &c[2], &c[1], &c[0], index).map(Some);
    }
    let binomial = c[1..degree].iter().all(Integer::is_zero);
    if binomial {
        return binomial_root(ctx, &c[degree], &c[0], degree, index).map(Some);
    }
    Ok(None)
}

fn number(ctx: &Ctx<'_>, value: &Rational) -> Result<Expr, Error> {
    if value.is_integer() {
        ctx.integer(value.numerator().clone())
    } else {
        ctx.rational(value.clone())
    }
}

/// `(-b ∓ √D) / (2a)` with `D = b² - 4ac`, `a > 0`: index 0 takes the minus
/// sign (the smaller real root, or the negative imaginary part).
fn quadratic(
    ctx: &Ctx<'_>,
    a: &Integer,
    b: &Integer,
    c: &Integer,
    index: usize,
) -> Result<Expr, Error> {
    let run = ctx.run();
    let discriminant = b
        .multiply(b, run)?
        .subtract(&a.multiply(c, run)?.shift_left(2));
    let twice_a = a.shift_left(1);
    let half = Rational::new(Integer::ONE, Integer::from_i64(2), run)?;
    let root = ctx.power(ctx.integer(discriminant)?, ctx.rational(half)?)?;
    let sign = if index == 0 {
        Integer::from_i64(-1)
    } else {
        Integer::ONE
    };
    let scale = number(ctx, &Rational::new(sign, twice_a.clone(), run)?)?;
    let constant = number(ctx, &Rational::new(b.negate(), twice_a, run)?)?;
    ctx.add(constant, ctx.multiply(scale, root)?)
}

/// Root `index` of `a x^n + b`: `x^n = q = -b/a`, so the roots are
/// `|q|^(1/n) (-1)^t` with `t = (2j + s)/n`, `s = 0` for `q > 0` and 1
/// otherwise. Ordered as roots are: the real ones ascending (`t = 1`, then
/// `t = 0`), then by real part (`cos πt` ascending, so the angle
/// `min(t, 2 - t)` descending), negative imaginary part (`t > 1`) first.
fn binomial_root(
    ctx: &Ctx<'_>,
    a: &Integer,
    b: &Integer,
    degree: usize,
    index: usize,
) -> Result<Expr, Error> {
    let run = ctx.run();
    let quotient = Rational::new(b.negate(), a.clone(), run)?;
    let shift = if quotient.signum() > 0 { 0 } else { 1 };
    let n = degree as i64;
    // Angles as numerators over n, in [0, 2n).
    let mut angles: Vec<i64> = (0..n).map(|j| 2 * j + shift).collect();
    let key = |t: i64| -> (u8, i64, bool) {
        if t == 0 || t == n {
            // Real: -ρ (t = n) before ρ (t = 0).
            (0, if t == n { 0 } else { 1 }, false)
        } else {
            let angle = t.min(2 * n - t);
            (1, -angle, t < n)
        }
    };
    angles.sort_by_key(|&t| key(t));
    let t = angles[index];
    let radius = ctx.power(
        number(ctx, &quotient.abs())?,
        ctx.rational(Rational::new(Integer::ONE, Integer::from_i64(n), run)?)?,
    )?;
    if t == 0 {
        return Ok(radius);
    }
    let minus_one = ctx.integer(Integer::from_i64(-1))?;
    let exponent = Rational::new(Integer::from_i64(t), Integer::from_i64(n), run)?;
    let unit = ctx.power(minus_one, number(ctx, &exponent)?)?;
    ctx.multiply(radius, unit)
}
