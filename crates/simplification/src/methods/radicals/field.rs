//! A small closed multiquadratic field. A key `d` denotes the positive
//! square root of a square-free integer; key 1 is the rational part.

pub(super) mod closed;
pub(super) mod grouped;
pub(super) mod mixed_square;
pub(super) mod nested;
pub(super) mod sparse_square;

use std::collections::BTreeMap;

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, Integer, NodeView, Rational};

use crate::rewrite::{arguments_of, factor_slice, half, power_parts, product, sum};

type Form = BTreeMap<u64, Rational>;
const MAX_TERMS: usize = 32;
const MAX_RADICAND: u64 = 1_000_000;

fn number(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(z) => Some(Rational::from_integer(z.clone())),
        NodeView::Rational(q) => Some(q.clone()),
        _ => None,
    })
}

fn integer(n: u64) -> Rational {
    Rational::from_integer(Integer::from_i64(n as i64))
}

fn add(ctx: &Ctx<'_>, out: &mut Form, d: u64, q: Rational) -> Result<(), Error> {
    let q = match out.remove(&d) {
        Some(previous) => previous.add(&q, ctx.run())?,
        None => q,
    };
    if !q.is_zero() {
        out.insert(d, q);
    }
    Ok(())
}

fn read(ctx: &Ctx<'_>, e: Expr, half: Expr) -> Result<Option<Form>, Error> {
    let Some(terms) = arguments_of(ctx, e, B::Add.id())? else {
        return Ok(None);
    };
    if terms.len() > MAX_TERMS {
        return Ok(None);
    }
    let mut out = Form::new();
    let mut primes = 1;
    for &term in terms {
        ctx.check()?;
        if let Some(q) = number(ctx, term)? {
            add(ctx, &mut out, 1, q)?;
            continue;
        }
        let (q, root) = match *factor_slice(ctx, &term)? {
            [a, b] => match (number(ctx, a)?, number(ctx, b)?) {
                (Some(q), None) => (q, b),
                (None, Some(q)) => (q, a),
                _ => return Ok(None),
            },
            [e] => (Rational::ONE, e),
            _ => return Ok(None),
        };
        let (base, exponent) = power_parts(ctx, root)?;
        if exponent != Some(half) {
            return Ok(None);
        }
        let NodeView::Integer(k) = ctx.view(base)? else {
            return Ok(None);
        };
        let Some(k) = k.to_i64().and_then(|n| u64::try_from(n).ok()) else {
            return Ok(None);
        };
        if !(1..=MAX_RADICAND).contains(&k) {
            return Ok(None);
        }
        let (scale, d) = square_free(k);
        primes *= d / gcd(primes, d);
        if primes > MAX_RADICAND || count_primes(primes) > 5 {
            return Ok(None);
        }
        add(ctx, &mut out, d, q.multiply(&integer(scale), ctx.run())?)?;
    }
    Ok(Some(out))
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// Only bounded radical literals reach these loops. No large integer
/// factorization is needed to recognize the field.
fn square_free(mut n: u64) -> (u64, u64) {
    let mut d = 1;
    let mut scale = 1;
    let mut p = 2;
    while p * p <= n {
        while n.is_multiple_of(p * p) {
            n /= p * p;
            scale *= p;
        }
        if n.is_multiple_of(p) {
            d *= p;
            n /= p;
        }
        p += 1;
    }
    (scale, d * n)
}

fn first_prime(n: u64) -> u64 {
    (2..=n.isqrt()).find(|p| n.is_multiple_of(*p)).unwrap_or(n)
}

fn count_primes(mut d: u64) -> usize {
    let mut count = 0;
    while d > 1 {
        d /= first_prime(d);
        count += 1;
    }
    count
}

fn multiply(ctx: &Ctx<'_>, a: &Form, b: &Form) -> Result<Form, Error> {
    let mut out = Form::new();
    for (&x, p) in a {
        ctx.check()?;
        for (&y, q) in b {
            let common = gcd(x, y);
            let c = p
                .multiply(q, ctx.run())?
                .multiply(&integer(common), ctx.run())?;
            add(ctx, &mut out, (x / common) * (y / common), c)?;
        }
    }
    Ok(out)
}

/// Invert `A + √p B` by first inverting its norm `A² − p B²` in the
/// strictly smaller field, then multiplying by `A − √p B`.
fn invert(ctx: &Ctx<'_>, form: &Form) -> Result<Option<Form>, Error> {
    let Some((&d, _)) = form.last_key_value() else {
        return Ok(None);
    };
    if d == 1 {
        return Ok(Some(Form::from([(1, form[&1].reciprocal()?)])));
    }
    let p = first_prime(d);
    let (mut a, mut b) = (Form::new(), Form::new());
    for (&d, q) in form {
        if d.is_multiple_of(p) {
            b.insert(d / p, q.clone());
        } else {
            a.insert(d, q.clone());
        }
    }
    let mut norm = multiply(ctx, &a, &a)?;
    let scale = integer(p).negate();
    for (d, q) in multiply(ctx, &b, &b)? {
        add(ctx, &mut norm, d, q.multiply(&scale, ctx.run())?)?;
    }
    let Some(norm_inverse) = invert(ctx, &norm)? else {
        return Ok(None);
    };
    for (d, q) in b {
        a.insert(d * p, q.negate());
    }
    Ok(Some(multiply(ctx, &a, &norm_inverse)?))
}

pub(super) fn reciprocal(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Expr>, Error> {
    let half = half(ctx)?;
    let Some(form) = read(ctx, e, half)? else {
        return Ok(None);
    };
    let Some(inverse) = invert(ctx, &form)? else {
        return Ok(None);
    };
    if inverse.len() > form.len() {
        // This candidate cannot shrink the number of surd terms. Do not
        // return an expanded field representation as a simplification.
        return Ok(None);
    }
    let one = ctx.integer(Integer::ONE)?;
    // Share large denominators across the sum. When this reciprocal is
    // multiplied by the old rational numerator, construction can cancel
    // that scale without distributing across the new expression.
    let mut denominator = Integer::ZERO;
    for q in inverse.values() {
        denominator = denominator.gcd(q.denominator(), ctx.run())?;
    }
    let scale = Rational::from_integer(denominator);
    let mut terms = Vec::with_capacity(inverse.len());
    for (d, q) in inverse {
        let root = if d == 1 {
            one
        } else {
            ctx.power(ctx.integer(Integer::from_i64(d as i64))?, half)?
        };
        terms.push(product(
            ctx,
            &[ctx.rational(q.multiply(&scale, ctx.run())?)?, root],
        )?);
    }
    Ok(Some(ctx.multiply(
        ctx.rational(scale.reciprocal()?)?,
        sum(ctx, &terms)?,
    )?))
}
