//! Coefficient recurrences: each function of a series is one pass over its
//! coefficients, `O(n²)` operations for `n` terms, derived from a linear
//! differential equation the function satisfies (the J. C. P. Miller
//! recurrence for powers, `e′ = e·w′` for `exp`, `(1 + r)·l′ = r′` for
//! `log`, the coupled pairs for `sin`/`cos` and `sinh`/`cosh`). Indices
//! are exponents in units of `1/q`; the recurrences hold in the index
//! variable `s = t^(1/q)`, so they serve Puiseux series unchanged.

use verin_kernel::{Ctx, Error, Integer, Rational};

use super::coefficient::{Arithmetic, Coefficient};
use super::truncated::{Bound, EXACT, MAX_GRID, Series, grid_too_large};

/// How many coefficients a result of a function applied to `w` (with no
/// constant term) can carry: up to `w`'s remainder, and no further than
/// `bound` asks.
fn length(w: &Series, bound: Bound) -> Result<usize, Error> {
    let wanted = bound.units(w.denominator);
    let available = if w.is_exact() { EXACT } else { w.order };
    count(wanted.min(available))
}

/// `n` coefficients, at least none, where that many can be stored.
fn count(n: i64) -> Result<usize, Error> {
    if n > MAX_GRID {
        return Err(grid_too_large());
    }
    Ok(n.max(0) as usize)
}

/// The log powers `(remainder, coefficients)` after summing powers of
/// `w` up to the length: each power multiplies the coefficients' log
/// degree.
fn composed_logs(w: &Series, length: usize) -> (u32, u32) {
    if w.logs == 0 && w.coefficient_logs == 0 {
        return (0, 0);
    }
    let valuation = w.valuation().unwrap_or(1).max(1);
    let powers = (length as i64 / valuation + 1) as u32;
    let coefficients = w.coefficient_logs.saturating_mul(powers);
    (w.logs.saturating_add(coefficients), coefficients)
}

fn finish(w: &Series, coefficients: Vec<Coefficient>, length: usize) -> Series {
    let order = if w.is_exact() && coefficients.len() < length {
        EXACT
    } else {
        length as i64
    };
    let (logs, coefficient_logs) = composed_logs(w, length);
    Series {
        denominator: w.denominator,
        start: 0,
        coefficients,
        order,
        logs,
        coefficient_logs,
    }
    .normalized()
}

/// `exp(w)` for `w` with no constant term.
pub(crate) fn exp(
    arithmetic: &Arithmetic<'_, '_>,
    w: &Series,
    bound: Bound,
) -> Result<Series, Error> {
    let n = length(w, bound)?;
    if let Some(coefficients) = super::exponential_basis::exp(arithmetic.ctx, w, n)? {
        return Ok(finish(w, coefficients, n));
    }
    let mut e: Vec<Coefficient> = Vec::with_capacity(n);
    if n > 0 {
        e.push(Coefficient::one());
    }
    for k in 1..n as i64 {
        arithmetic.ctx.check()?;
        let mut terms = Vec::new();
        for j in w.start.max(1)..(k + 1).min(w.start + w.coefficients.len() as i64) {
            let wj = &w.coefficients[(j - w.start) as usize];
            if wj.is_zero() || e[(k - j) as usize].is_zero() {
                continue;
            }
            terms.push(arithmetic.multiply(&arithmetic.scale(wj, j)?, &e[(k - j) as usize])?);
        }
        let total = arithmetic.sum(terms)?;
        e.push(arithmetic.divide_integer(&total, k)?);
    }
    Ok(finish(w, e, n))
}

/// `log(1 + r)` for `r` with no constant term.
pub(crate) fn log_one_plus(
    arithmetic: &Arithmetic<'_, '_>,
    r: &Series,
    bound: Bound,
) -> Result<Series, Error> {
    let n = length(r, bound)?;
    if let Some(coefficients) = super::exponential_basis::log_one_plus(arithmetic.ctx, r, n)? {
        return Ok(finish(r, coefficients, n));
    }
    let mut l: Vec<Coefficient> = Vec::with_capacity(n);
    if n > 0 {
        l.push(Coefficient::zero());
    }
    for k in 1..n as i64 {
        arithmetic.ctx.check()?;
        let mut terms = Vec::new();
        if let Some(rk) = r.at_ref(k) {
            terms.push(arithmetic.scale(rk, k)?);
        }
        let end = k.min(r.start + r.coefficients.len() as i64);
        for i in (r.start.max(1)..end).rev() {
            let ri = &r.coefficients[(i - r.start) as usize];
            let j = k - i;
            if ri.is_zero() || l[j as usize].is_zero() {
                continue;
            }
            let term = arithmetic.multiply(&arithmetic.scale(&l[j as usize], j)?, ri)?;
            terms.push(arithmetic.negate(&term)?);
        }
        let total = arithmetic.sum(terms)?;
        l.push(arithmetic.divide_integer(&total, k)?);
    }
    Ok(finish(r, l, n))
}

/// `(sin(w), cos(w))`, or `(sinh(w), cosh(w))` when `hyperbolic`, for `w`
/// with no constant term.
pub(crate) fn sine_cosine(
    arithmetic: &Arithmetic<'_, '_>,
    w: &Series,
    bound: Bound,
    hyperbolic: bool,
) -> Result<(Series, Series), Error> {
    let n = length(w, bound)?;
    if n >= super::exponential_basis::MIN_LENGTH
        && let Some([sine, cosine]) =
            super::exponential_basis::sine_cosine(arithmetic.ctx, w, n, hyperbolic)?
    {
        return Ok((finish(w, sine, n), finish(w, cosine, n)));
    }
    let mut s: Vec<Coefficient> = Vec::with_capacity(n);
    let mut c: Vec<Coefficient> = Vec::with_capacity(n);
    if n > 0 {
        s.push(Coefficient::zero());
        c.push(Coefficient::one());
    }
    for k in 1..n as i64 {
        arithmetic.ctx.check()?;
        let mut sine_terms = Vec::new();
        let mut cosine_terms = Vec::new();
        for j in w.start.max(1)..(k + 1).min(w.start + w.coefficients.len() as i64) {
            let wj = &w.coefficients[(j - w.start) as usize];
            if wj.is_zero() {
                continue;
            }
            let scaled = arithmetic.scale(wj, j)?;
            let previous = (k - j) as usize;
            if !c[previous].is_zero() {
                sine_terms.push(arithmetic.multiply(&scaled, &c[previous])?);
            }
            if !s[previous].is_zero() {
                cosine_terms.push(arithmetic.multiply(&scaled, &s[previous])?);
            }
        }
        let sine = arithmetic.divide_integer(&arithmetic.sum(sine_terms)?, k)?;
        let cosine = arithmetic.divide_integer(&arithmetic.sum(cosine_terms)?, k)?;
        s.push(sine);
        c.push(if hyperbolic {
            cosine
        } else {
            arithmetic.negate(&cosine)?
        });
    }
    Ok((finish(w, s, n), finish(w, c, n)))
}

/// `a^p` for a normalized `a` (leading coefficient `c₀` at `t^(v/q)`),
/// given `leading = c₀^p` chosen on the right branch by the caller and the
/// result's leading exponent `start` (units of `1/q`, so `v·p` must be a
/// multiple of `1/q`: the caller ramifies first). The Miller recurrence:
/// `b_k = (1/(k·c₀)) Σ_{j=1..k} ((p + 1)·j - k)·a_j·b_{k-j}`, from
/// `a·b′ = p·a′·b`.
pub(crate) fn power(
    arithmetic: &Arithmetic<'_, '_>,
    a: &Series,
    exponent: &Coefficient,
    leading: Coefficient,
    start: i64,
    bound: Bound,
) -> Result<Series, Error> {
    let v = a.start;
    let relative_available = if a.is_exact() { EXACT } else { a.order - v };
    let relative_wanted = bound.units(a.denominator) - start;
    if a.is_exact() && a.coefficients.len() == 1 && a.coefficient_logs == 0 {
        return Ok(Series::exact(start, a.denominator, vec![leading]));
    }
    let n = count(relative_available.min(relative_wanted))?;
    let c0 = a.coefficients[0].clone();
    let p_plus_one = arithmetic.add(exponent, &Coefficient::one())?;
    let mut b: Vec<Coefficient> = Vec::with_capacity(n);
    if n > 0 {
        b.push(leading);
    }
    // At short lengths the scaled lattice costs more than the recurrence,
    // especially when only the last few coefficients can be nonzero.
    if n >= 96
        && let (Coefficient::Rational(p), Coefficient::Rational(leading)) = (exponent, &b[0])
        && let Some(coefficients) =
            super::rational_product::sparse_power(arithmetic.ctx, &a.coefficients, p, leading, n)?
    {
        b = coefficients;
    } else if n >= 64
        && c0.is_one()
        && b[0].is_one()
        && let Coefficient::Rational(p) = exponent
        && !p.is_integer()
    {
        integral_power_prefix(arithmetic.ctx, &a.coefficients, p, n, &mut b)?;
    }
    for k in b.len() as i64..n as i64 {
        arithmetic.ctx.check()?;
        let mut terms = Vec::new();
        for j in 1..=k.min(a.coefficients.len() as i64 - 1) {
            let aj = &a.coefficients[j as usize];
            let previous = &b[(k - j) as usize];
            if aj.is_zero() || previous.is_zero() {
                continue;
            }
            let weight = arithmetic
                .subtract(&arithmetic.scale(&p_plus_one, j)?, &Coefficient::integer(k))?;
            if weight.is_zero() {
                continue;
            }
            terms.push(arithmetic.multiply(&arithmetic.multiply(&weight, aj)?, previous)?);
        }
        let total = arithmetic.sum(terms)?;
        let divisor = arithmetic.scale(&c0, k)?;
        // `leading = c₀^p` recorded c₀ already.
        b.push(arithmetic.divide_by_required(&total, &divisor)?);
    }
    // Truncated at the bound even for a natural power of a polynomial.
    let order = start + n as i64;
    Ok(Series {
        denominator: a.denominator,
        start,
        coefficients: b,
        order,
        logs: a
            .logs
            .saturating_add(a.coefficient_logs.saturating_mul(n as u32)),
        coefficient_logs: a.coefficient_logs.saturating_mul(n as u32),
    }
    .normalized())
}

/// For an integral germ with unit constant, use the integer numerator of
/// Miller's recurrence. A nonexact division ends this prefix; the caller
/// keeps the exact coefficients and resumes over Q at the same degree.
fn integral_power_prefix(
    ctx: &Ctx<'_>,
    coefficients: &[Coefficient],
    exponent: &Rational,
    n: usize,
    output: &mut Vec<Coefficient>,
) -> Result<(), Error> {
    let (Some(r), Some(s)) = (
        exponent.numerator().to_i64(),
        exponent.denominator().to_i64(),
    ) else {
        return Ok(());
    };
    let (r, s) = (i128::from(r), i128::from(s));
    let mut terms = Vec::new();
    for (j, coefficient) in coefficients.iter().take(n).enumerate().skip(1) {
        ctx.check()?;
        let Coefficient::Rational(c) = coefficient else {
            return Ok(());
        };
        if !c.is_integer() {
            return Ok(());
        }
        if !c.is_zero() {
            terms.push((j, (r + s) * j as i128, c.numerator()));
        }
    }
    let mut values = Vec::with_capacity(n);
    values.push(Integer::ONE);
    for k in 1..n {
        ctx.check()?;
        let divisor = s * k as i128;
        let mut sum = Integer::ZERO;
        for &(j, weight, c) in terms.iter().take_while(|(j, _, _)| *j <= k) {
            let b = &values[k - j];
            if !b.is_zero() && weight != divisor {
                let term = b.multiply(c, ctx.run())?;
                sum =
                    sum.add_owned(term.multiply(&Integer::from_i128(weight - divisor), ctx.run())?);
            }
        }
        let (value, remainder) = sum.divide_floor(&Integer::from_i128(divisor), ctx.run())?;
        if !remainder.is_zero() {
            break;
        }
        values.push(value);
    }
    output.extend(
        values
            .into_iter()
            .skip(1)
            .map(|x| Coefficient::Rational(Rational::from_integer(x))),
    );
    Ok(())
}

/// `a^n` for a natural `n ≥ 1` by repeated squaring: no division, so a
/// symbolic leading coefficient (`sin(2)`) never appears in a denominator
/// (Miller's recurrence divides by it). `a` is normalized and nonzero.
pub(crate) fn natural_power(
    arithmetic: &Arithmetic<'_, '_>,
    a: &Series,
    n: u64,
    bound: Bound,
) -> Result<Series, Error> {
    let v = a.start;
    let n_signed = i64::try_from(n).unwrap_or(i64::MAX);
    let shift = v.saturating_mul(n_signed);
    // The unit-valuation factor u = a·t^(-v), wanted below `relative`.
    let relative = bound.units(a.denominator).saturating_sub(shift);
    let unit = a.clone().shifted(-v).truncated(relative.max(0));
    let mut result = Series::constant(Coefficient::one());
    let mut square = unit;
    let mut remaining = n;
    while remaining > 0 {
        arithmetic.ctx.check()?;
        if remaining & 1 == 1 {
            result = Series::multiply(arithmetic, &result, &square)?.truncated(relative.max(0));
        }
        remaining >>= 1;
        if remaining > 0 {
            square = Series::multiply(arithmetic, &square, &square)?.truncated(relative.max(0));
        }
    }
    Ok(result.shifted(shift).normalized())
}

/// The reciprocal of a normalized `a` (leading coefficient `c₀`), to the
/// bound: `b₀ = 1/c₀`, `b_k = -(1/c₀) Σ_{j=1..k} a_j b_{k-j}`.
pub(crate) fn reciprocal(
    arithmetic: &Arithmetic<'_, '_>,
    a: &Series,
    bound: Bound,
) -> Result<Series, Error> {
    let minus_one = Coefficient::integer(-1);
    let c0 = a.coefficients[0].clone();
    let leading = arithmetic.divide(&Coefficient::one(), &c0)?;
    power(arithmetic, a, &minus_one, leading, -a.start, bound)
}

/// `d/dt` of a series in `t`: `t^e ↦ e·t^(e-1)`; the remainder loses one.
pub(crate) fn derivative(arithmetic: &Arithmetic<'_, '_>, a: &Series) -> Result<Series, Error> {
    let q = a.denominator;
    let mut coefficients = Vec::with_capacity(a.coefficients.len());
    for (i, c) in a.coefficients.iter().enumerate() {
        let index = a.start + i as i64;
        coefficients.push(arithmetic.scale_rational(c, index, q)?);
    }
    Ok(Series {
        denominator: q,
        start: a.start - q,
        coefficients,
        order: if a.is_exact() { EXACT } else { a.order - q },
        logs: a.logs,
        coefficient_logs: a.coefficient_logs,
    }
    .normalized())
}

/// An antiderivative in `t` with constant term `constant`:
/// `t^e ↦ t^(e+1)/(e+1)`; a `t^-1` term becomes `log_t` (given as an
/// expression coefficient). The remainder gains one.
pub(crate) fn integral(
    arithmetic: &Arithmetic<'_, '_>,
    a: &Series,
    constant: Coefficient,
    log_t: impl FnOnce() -> Result<Coefficient, Error>,
) -> Result<Series, Error> {
    let q = a.denominator;
    let start = (a.start + q).min(0);
    let end = if a.is_exact() {
        a.start + a.coefficients.len() as i64 + q
    } else {
        a.order + q
    };
    let mut coefficients = vec![Coefficient::zero(); (end - start).max(0) as usize];
    let mut coefficient_logs = a.coefficient_logs;
    let mut log_t = Some(log_t);
    for (i, c) in a.coefficients.iter().enumerate() {
        let index = a.start + i as i64;
        if c.is_zero() {
            continue;
        }
        let target = (index + q - start) as usize;
        if index == -q {
            let log = (log_t.take().expect("one t^-1 term"))()?;
            coefficients[target] =
                arithmetic.add(&coefficients[target], &arithmetic.multiply(c, &log)?)?;
            coefficient_logs = a.coefficient_logs + 1;
        } else {
            coefficients[target] = arithmetic.scale_rational(c, q, index + q)?;
        }
    }
    if 0 >= start && ((-start) as usize) < coefficients.len() {
        let slot = (-start) as usize;
        coefficients[slot] = arithmetic.add(&coefficients[slot], &constant)?;
    } else if !constant.is_zero() {
        // The constant lies beyond the remainder: it is absorbed.
    }
    Ok(Series {
        denominator: q,
        start,
        coefficients,
        order: if a.is_exact() { EXACT } else { a.order + q },
        logs: a.logs,
        coefficient_logs,
    }
    .normalized())
}
