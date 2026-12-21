//! Factor a square class shared by a subset of terms in a closed surd sum.
//! When coefficients have large fractions, also collect their common
//! denominator without distributing it back over the result.

use verin_kernel::{Ctx, Error, Expr, Integer, Rational};

use super::{Form, closed, first_prime, read};
use crate::rewrite::{half, product, sum};

pub(in crate::methods::radicals) fn candidates(
    ctx: &Ctx<'_>,
    input: Expr,
    scale_fractions: bool,
) -> Result<Vec<Expr>, Error> {
    let h = half(ctx)?;
    let Some(form) = read(ctx, input, h)? else {
        return Ok(Vec::new());
    };
    if !(4..=16).contains(&form.len()) {
        return Ok(Vec::new());
    }
    let run = ctx.run();
    let mut denominator = Integer::ONE;
    if scale_fractions {
        if !form.values().any(|q| q.denominator().bit_length() > 64) {
            return Ok(Vec::new());
        }
        for q in form.values() {
            let gcd = denominator.gcd(q.denominator(), run)?;
            denominator = denominator
                .divide_floor(&gcd, run)?
                .0
                .multiply(q.denominator(), run)?;
        }
    }
    let scale = Rational::from_integer(denominator.clone());
    let form: Form = form
        .into_iter()
        .map(|(d, q)| Ok((d, q.multiply(&scale, run)?)))
        .collect::<Result<_, Error>>()?;
    let inverse = ctx.rational(scale.reciprocal()?)?;
    let mut primes = Vec::new();
    for &key in form.keys() {
        let mut d = key;
        while d > 1 {
            let p = first_prime(d);
            if !primes.contains(&p) {
                primes.push(p);
            }
            d /= p;
        }
    }
    let mut outputs = Vec::new();
    for p in primes {
        let (mut a, mut b) = (Form::new(), Form::new());
        for (&d, q) in &form {
            if d % p == 0 {
                b.insert(d / p, q.clone());
            } else {
                a.insert(d, q.clone());
            }
        }
        if b.len() < 2 {
            continue;
        }
        // A common rational scale (often 2) belongs alongside √p, not
        // independently on every term in the subgroup.
        let mut content = Integer::ZERO;
        let common_denominator = b.values().next().expect("nonempty").denominator().clone();
        if b.values().all(|q| q.denominator() == &common_denominator) {
            for q in b.values() {
                content = content.gcd(q.numerator(), run)?;
            }
        } else {
            content = Integer::ONE;
        }
        let content = Rational::from_integer(content);
        let reciprocal = content.reciprocal()?;
        for q in b.values_mut() {
            *q = q.multiply(&reciprocal, run)?;
        }
        let grouped = product(
            ctx,
            &[
                ctx.rational(content)?,
                ctx.power(ctx.integer(Integer::from_u64(p))?, h)?,
                closed::render(ctx, &b, h)?,
            ],
        )?;
        // Keep this sum flat; a nested sum is canonicalized by construction.
        let value = sum(ctx, &[closed::render(ctx, &a, h)?, grouped])?;
        outputs.push(ctx.multiply(inverse, value)?);
    }
    Ok(outputs)
}
