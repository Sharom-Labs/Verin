//! Finite exact formulas for the orthogonal polynomial namespace.

use verin_kernel::{
    BuiltinFunction as B, Construction, Ctx, Error, ErrorKind, Expr, Integer, NodeView, Rational,
    RuleOutcome,
};

#[derive(Clone, Copy)]
pub(super) enum Family {
    T,
    U,
    H,
    He,
    Legendre,
    Associated,
    Laguerre,
    Gegenbauer,
    Jacobi,
    Harmonic,
    Bernoulli,
}

pub(super) fn construct(c: &mut Construction<'_, '_>, f: Family) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let args = c.arguments();
    let (x, degree) = if matches!(f, Family::Harmonic) {
        (args[2], args[0])
    } else {
        (args[0], args[1])
    };
    let NodeView::Integer(degree) = ctx.view(degree)? else {
        return Ok(RuleOutcome::Keep);
    };
    if degree.is_negative() {
        return Ok(RuleOutcome::Keep);
    }
    if let Some(value) = exact_point(ctx, f, args, x, degree)? {
        return Ok(RuleOutcome::Replace(value));
    }
    // The coefficient formulas index up to twice the degree. For all
    // representable indices use the ordinary run budget, not a degree cutoff.
    let Some(n) = degree
        .to_i64()
        .filter(|&n| n <= i64::MAX / 2 && usize::try_from(2 * n).is_ok())
    else {
        return Ok(RuleOutcome::Keep);
    };
    let value = match f {
        Family::T | Family::U | Family::H | Family::He => recurrence(ctx, f, x, n)?,
        Family::Legendre => legendre_derivative(ctx, x, n, 0)?,
        Family::Associated => {
            let Some(m) = literal(ctx, args[2])?.filter(|m| m.unsigned_abs() <= n as u64) else {
                return Ok(RuleOutcome::Keep);
            };
            let phase = phase_option(ctx, args[3])?;
            let p = associated_factor(ctx, x, n, m, phase)?;
            if m == 0 {
                p
            } else {
                let r = ctx.add(int(ctx, 1)?, ctx.multiply(int(ctx, -1)?, pow(ctx, x, 2)?)?)?;
                let exponent = ctx.rational(Rational::from_i128_ratio(i128::from(m.abs()), 2)?)?;
                ctx.multiply(p, ctx.power(r, exponent)?)?
            }
        }
        Family::Laguerre => laguerre(ctx, x, n, args[2])?,
        Family::Gegenbauer => gegenbauer(ctx, x, n, args[2])?,
        Family::Jacobi => jacobi(ctx, x, n, args[2], args[3])?,
        Family::Harmonic => {
            let Some(m) = literal(ctx, args[1])?.filter(|m| m.unsigned_abs() <= n as u64) else {
                return Ok(RuleOutcome::Keep);
            };
            spherical(ctx, n, m, x, args[3])?
        }
        Family::Bernoulli => bernoulli(ctx, x, n)?,
    };
    Ok(RuleOutcome::Replace(value))
}

/// Exact point values whose formulas do not require degree-sized work.
/// These checks precede the native-index conversion, just like the
/// Chebyshev endpoints. Unsupported orders remain named calls.
fn exact_point(
    ctx: &Ctx<'_>,
    f: Family,
    args: &[Expr],
    x: Expr,
    degree: &Integer,
) -> Result<Option<Expr>, Error> {
    let Some(point @ -1..=1) = literal(ctx, x)? else {
        return Ok(None);
    };
    let odd = || -> Result<bool, Error> {
        Ok(!degree
            .divide_floor(&Integer::from_i64(2), ctx.run())?
            .1
            .is_zero())
    };
    let parity = || -> Result<Integer, Error> {
        Ok(Integer::from_i64(if point < 0 && odd()? { -1 } else { 1 }))
    };
    let value = match (f, point) {
        (Family::T | Family::Legendre, -1 | 1) => parity()?,
        (Family::U, -1 | 1) => {
            let n = degree.add(&Integer::ONE);
            if point < 0 && odd()? { n.negate() } else { n }
        }
        (Family::Legendre | Family::T | Family::U | Family::H | Family::He, 0) if odd()? => {
            Integer::ZERO
        }
        (Family::Gegenbauer, 0) if ctx.facts(args[2])?.is_finite_scalar() && odd()? => {
            Integer::ZERO
        }
        (Family::Laguerre, 0) | (Family::Jacobi | Family::Gegenbauer, -1 | 1) => {
            let shift = match f {
                Family::Laguerre => literal(ctx, args[2])?,
                Family::Jacobi => {
                    let shape = if point == 1 { 2 } else { 3 };
                    if !ctx.facts(args[5 - shape])?.is_finite_scalar() {
                        return Ok(None);
                    }
                    literal(ctx, args[shape])?
                }
                Family::Gegenbauer => {
                    // (2 alpha)_n / n! = choose(n + 2 alpha - 1, n).
                    if !matches!(
                        ctx.view(args[2])?,
                        NodeView::Integer(_) | NodeView::Rational(_)
                    ) {
                        return Ok(None);
                    }
                    let twice = times(ctx, 2, args[2])?;
                    literal(ctx, twice)?.and_then(|k| k.checked_sub(1))
                }
                _ => unreachable!(),
            };
            let Some(shift @ -128..=128) = shift else {
                return Ok(None);
            };
            let value = shifted_binomial(ctx, degree, shift)?;
            if point < 0 && odd()? {
                value.negate()
            } else {
                value
            }
        }
        (Family::Associated, -1 | 1) => {
            let NodeView::Integer(order) = ctx.view(args[2])? else {
                return Ok(None);
            };
            if &order.abs() > degree {
                return Ok(None);
            }
            // The phase is required even at an endpoint where it does not
            // affect the result.
            let _ = phase_option(ctx, args[3])?;
            if order.is_zero() {
                parity()?
            } else {
                Integer::ZERO
            }
        }
        (Family::Bernoulli, 0 | 1) if degree > &Integer::ONE && odd()? => Integer::ZERO,
        _ => return Ok(None),
    };
    Ok(Some(ctx.integer(value)?))
}

/// The polynomial normalization at the endpoint is choose(n+a,n).
/// Positive a uses symmetry to index by a instead of n. Negative a
/// either gives zero or has the finite signed binomial at −a−1.
fn shifted_binomial(ctx: &Ctx<'_>, degree: &Integer, shift: i64) -> Result<Integer, Error> {
    let (base, count) = if shift >= 0 {
        (degree.clone(), shift)
    } else if let Some(n) = degree.to_i64().filter(|&n| n < -shift) {
        (Integer::from_i64(-shift - 1 - n), n)
    } else {
        return Ok(Integer::ZERO);
    };
    let mut result = Integer::ONE;
    for k in 1..=count {
        ctx.check()?;
        let k = Integer::from_i64(k);
        result = result
            .multiply(&base.add(&k), ctx.run())?
            .divide_floor(&k, ctx.run())?
            .0;
    }
    Ok(if shift < 0 && count % 2 == 1 {
        result.negate()
    } else {
        result
    })
}

fn phase_option(ctx: &Ctx<'_>, arg: Expr) -> Result<bool, Error> {
    match ctx.view(arg)? {
        NodeView::Call {
            function,
            arguments: [],
        } if function == B::True.id() => Ok(true),
        NodeView::Call {
            function,
            arguments: [],
        } if function == B::False.id() => Ok(false),
        _ => Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "condon_shortley_phase".into(),
            },
            "expected true or false",
        )),
    }
}

fn literal(ctx: &Ctx<'_>, x: Expr) -> Result<Option<i64>, Error> {
    Ok(match ctx.view(x)? {
        NodeView::Integer(i) => i.to_i64(),
        _ => None,
    })
}

fn int(ctx: &Ctx<'_>, n: i64) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(n))
}
fn pow(ctx: &Ctx<'_>, x: Expr, n: i64) -> Result<Expr, Error> {
    if n == 0 {
        int(ctx, 1)
    } else {
        ctx.power(x, int(ctx, n)?)
    }
}
fn times(ctx: &Ctx<'_>, n: i64, x: Expr) -> Result<Expr, Error> {
    ctx.multiply(int(ctx, n)?, x)
}
fn div(ctx: &Ctx<'_>, x: Expr, n: i64) -> Result<Expr, Error> {
    ctx.multiply(
        ctx.rational(Rational::from_i128_ratio(1, i128::from(n))?)?,
        x,
    )
}
fn add_int(ctx: &Ctx<'_>, n: i64, x: Expr) -> Result<Expr, Error> {
    ctx.add(int(ctx, n)?, x)
}

fn recurrence(ctx: &Ctx<'_>, f: Family, x: Expr, n: i64) -> Result<Expr, Error> {
    let mut a = int(ctx, 1)?;
    if n == 0 {
        return Ok(a);
    }
    let (v, first) = match f {
        Family::T => (times(ctx, 2, x)?, x),
        Family::U | Family::H => {
            let t = times(ctx, 2, x)?;
            (t, t)
        }
        Family::He => (x, x),
        _ => unreachable!(),
    };
    let mut b = first;
    for k in 1..n {
        ctx.check()?;
        let c = match f {
            Family::H => 2 * k,
            Family::He => k,
            _ => 1,
        };
        (a, b) = (b, ctx.add(ctx.multiply(v, b)?, times(ctx, -c, a)?)?);
    }
    Ok(b)
}

fn factorials(ctx: &Ctx<'_>, n: i64) -> Result<Vec<Integer>, Error> {
    let mut result = vec![Integer::ONE];
    for k in 1..=n {
        ctx.check()?;
        result.push(result[k as usize - 1].multiply(&Integer::from_i64(k), ctx.run())?);
    }
    Ok(result)
}

fn legendre_derivative(ctx: &Ctx<'_>, x: Expr, n: i64, m: i64) -> Result<Expr, Error> {
    let f = factorials(ctx, 2 * n)?;
    let two_n = Integer::ONE.shift_left(n as u64);
    let mut sum = int(ctx, 0)?;
    for k in 0..=(n - m) / 2 {
        ctx.check()?;
        let p = n - 2 * k - m;
        let a = &f[(2 * n - 2 * k) as usize];
        let a = if k % 2 == 0 { a.clone() } else { a.negate() };
        let b = two_n
            .multiply(&f[k as usize], ctx.run())?
            .multiply(&f[(n - k) as usize], ctx.run())?
            .multiply(&f[p as usize], ctx.run())?;
        let coeff = ctx.rational(Rational::new(a, b, ctx.run())?)?;
        sum = ctx.add(sum, ctx.multiply(coeff, pow(ctx, x, p)?)?)?;
    }
    Ok(sum)
}

fn associated_factor(ctx: &Ctx<'_>, x: Expr, l: i64, m: i64, phase: bool) -> Result<Expr, Error> {
    let s = m.abs();
    let mut p = legendre_derivative(ctx, x, l, s)?;
    if m < 0 {
        let fac = factorials(ctx, l + s)?;
        let ratio = ctx.rational(Rational::new(
            fac[(l - s) as usize].clone(),
            fac[(l + s) as usize].clone(),
            ctx.run(),
        )?)?;
        p = ctx.multiply(ratio, p)?;
    }
    if phase == (m > 0) && s % 2 == 1 {
        p = times(ctx, -1, p)?;
    }
    Ok(p)
}

fn choose_row(ctx: &Ctx<'_>, a: Expr, n: i64) -> Result<Vec<Expr>, Error> {
    let mut result = vec![int(ctx, 1)?];
    for k in 1..=n {
        ctx.check()?;
        let t = ctx.multiply(result[k as usize - 1], add_int(ctx, 1 - k, a)?)?;
        result.push(div(ctx, t, k)?);
    }
    Ok(result)
}

fn laguerre(ctx: &Ctx<'_>, x: Expr, n: i64, alpha: Expr) -> Result<Expr, Error> {
    let row = choose_row(ctx, add_int(ctx, n, alpha)?, n)?;
    let minus_x = times(ctx, -1, x)?;
    let mut power_over_factorial = int(ctx, 1)?;
    let mut sum = row[n as usize];
    for k in 1..=n {
        ctx.check()?;
        power_over_factorial = div(ctx, ctx.multiply(power_over_factorial, minus_x)?, k)?;
        sum = ctx.add(
            sum,
            ctx.multiply(row[(n - k) as usize], power_over_factorial)?,
        )?;
    }
    Ok(sum)
}

fn gegenbauer(ctx: &Ctx<'_>, x: Expr, n: i64, alpha: Expr) -> Result<Expr, Error> {
    let two_x = times(ctx, 2, x)?;
    let f = factorials(ctx, n)?;
    let mut rise = vec![int(ctx, 1)?];
    for k in 1..=n {
        ctx.check()?;
        rise.push(ctx.multiply(rise[(k - 1) as usize], add_int(ctx, k - 1, alpha)?)?);
    }
    let mut sum = int(ctx, 0)?;
    for k in 0..=n / 2 {
        ctx.check()?;
        let p = n - 2 * k;
        let den = f[k as usize].multiply(&f[p as usize], ctx.run())?;
        let s = Integer::from_i64(if k % 2 == 0 { 1 } else { -1 });
        let coeff = ctx.rational(Rational::new(s, den, ctx.run())?)?;
        sum = ctx.add(
            sum,
            ctx.multiply(
                coeff,
                ctx.multiply(rise[(n - k) as usize], pow(ctx, two_x, p)?)?,
            )?,
        )?;
    }
    Ok(sum)
}

fn jacobi(ctx: &Ctx<'_>, x: Expr, n: i64, a: Expr, b: Expr) -> Result<Expr, Error> {
    let a = choose_row(ctx, add_int(ctx, n, a)?, n)?;
    let b = choose_row(ctx, add_int(ctx, n, b)?, n)?;
    let left = div(ctx, add_int(ctx, -1, x)?, 2)?;
    let right = div(ctx, add_int(ctx, 1, x)?, 2)?;
    let mut sum = int(ctx, 0)?;
    for k in 0..=n {
        ctx.check()?;
        let coefficient = ctx.multiply(a[k as usize], b[(n - k) as usize])?;
        let monomial = ctx.multiply(pow(ctx, left, n - k)?, pow(ctx, right, k)?)?;
        sum = ctx.add(sum, ctx.multiply(coefficient, monomial)?)?;
    }
    Ok(sum)
}

fn bernoulli(ctx: &Ctx<'_>, x: Expr, n: i64) -> Result<Expr, Error> {
    let scalar = |n| Rational::from_integer(Integer::from_i64(n));
    let mut numbers = vec![scalar(1)];
    for j in 1..=n {
        ctx.check()?;
        let mut s = scalar(0);
        let mut choose = scalar(1);
        for k in 0..j {
            ctx.check()?;
            s = s.add(
                &choose.multiply(&numbers[k as usize], ctx.run())?,
                ctx.run(),
            )?;
            choose = choose
                .multiply(&scalar(j + 1 - k), ctx.run())?
                .divide(&scalar(k + 1), ctx.run())?;
        }
        numbers.push(s.negate().divide(&scalar(j + 1), ctx.run())?);
    }
    let mut choose = scalar(1);
    let mut total = int(ctx, 0)?;
    for k in 0..=n {
        ctx.check()?;
        let c = ctx.rational(choose.multiply(&numbers[k as usize], ctx.run())?)?;
        total = ctx.add(total, ctx.multiply(c, pow(ctx, x, n - k)?)?)?;
        choose = choose
            .multiply(&scalar(n - k), ctx.run())?
            .divide(&scalar(k + 1), ctx.run())?;
    }
    Ok(total)
}

fn spherical(ctx: &Ctx<'_>, l: i64, m: i64, polar: Expr, azimuth: Expr) -> Result<Expr, Error> {
    let cos = ctx.construct_builtin(B::Cos, &[polar])?;
    let sin = ctx.construct_builtin(B::Sin, &[polar])?;
    let amplitude = associated_factor(ctx, cos, l, m, true)?;
    let amplitude = ctx.multiply(amplitude, pow(ctx, sin, m.abs())?)?;
    let f = factorials(ctx, l + m.abs())?;
    let p = f[(l - m) as usize].multiply(&Integer::from_i64(2 * l + 1), ctx.run())?;
    let q = f[(l + m) as usize].multiply(&Integer::from_i64(4), ctx.run())?;
    let factor = ctx.rational(Rational::new(p, q, ctx.run())?)?;
    let pi = crate::constants::pi(ctx)?;
    let normalization =
        ctx.construct_builtin(B::Sqrt, &[ctx.multiply(factor, pow(ctx, pi, -1)?)?])?;
    let imaginary = crate::constants::imaginary(ctx)?;
    let angle = ctx.multiply(imaginary, times(ctx, m, azimuth)?)?;
    let phase = ctx.construct_builtin(B::Exp, &[angle])?;
    ctx.multiply(ctx.multiply(normalization, amplitude)?, phase)
}
