//! Recover positive square roots over a small real multiquadratic field.
//! A radicand A + B√R has the form (√U + √V)² when U+V=A and
//! UV=B²R/4. Try a field element already present, or recover a rational
//! summand by comparing a nonconstant coefficient of A and UV.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView, Rational};

use super::{Form, add, closed, multiply, number};
use crate::rewrite::{arguments_of, factor_slice, power_parts, product, sum};
use verin_checking::checkers::roots::minimal::area;

pub(in crate::methods::radicals) fn recover(
    ctx: &Ctx<'_>,
    terms: &[Expr],
    half: Expr,
) -> Result<Option<Expr>, Error> {
    if !(3..=5).contains(&terms.len()) {
        return Ok(None);
    }
    let mut nested = Vec::new();
    let mut ordinary = Vec::new();
    for &term in terms {
        let factors = factor_slice(ctx, &term)?;
        let mut outer = None;
        for (index, &factor) in factors.iter().enumerate() {
            let (base, exponent) = power_parts(ctx, factor)?;
            if exponent == Some(half)
                && matches!(ctx.view(base)?, NodeView::Call { function, .. }
                if function == B::Add.id() || function == B::Multiply.id())
                && outer.replace((index, base)).is_some()
            {
                return Ok(None);
            }
        }
        if let Some((index, mut base)) = outer {
            let mut scale = Rational::ONE;
            if let Some(&[a, b]) = arguments_of(ctx, base, B::Multiply.id())?
                && let Some(q) = number(ctx, a)?
                && q.signum() > 0
            {
                scale = q;
                base = b;
            }
            let others: Vec<_> = factors
                .iter()
                .enumerate()
                .filter_map(|(i, &f)| (i != index).then_some(f))
                .collect();
            let scale = ctx.power(ctx.rational(scale)?, half)?;
            nested.push((base, ctx.multiply(scale, product(ctx, &others)?)?));
        } else {
            ordinary.push(term);
        }
    }
    let Some(&(pivot, _)) = nested.first() else {
        return Ok(None);
    };
    if !nested.iter().all(|&(base, _)| base == pivot) || ordinary.is_empty() {
        return Ok(None);
    }
    let coeff = sum(ctx, &nested.iter().map(|&(_, c)| c).collect::<Vec<_>>())?;
    if !nonnegative(ctx, coeff)? {
        return Ok(None);
    }
    let (Some(a), Some(r), Some(b)) = (
        closed::form(ctx, sum(ctx, &ordinary)?)?,
        closed::form(ctx, pivot)?,
        closed::form(ctx, coeff)?,
    ) else {
        return Ok(None);
    };
    let mut target = multiply(ctx, &multiply(ctx, &b, &b)?, &r)?;
    let quarter = Rational::from_i128_ratio(1, 4)?;
    for q in target.values_mut() {
        *q = q.multiply(&quarter, ctx.run())?;
    }
    let check = |u: &Form| -> Result<Option<Expr>, Error> {
        let mut v = a.clone();
        for (&k, q) in u {
            add(ctx, &mut v, k, q.negate())?;
        }
        if multiply(ctx, u, &v)? != target {
            return Ok(None);
        }
        let u = closed::render(ctx, u, half)?;
        let v = closed::render(ctx, &v, half)?;
        if !nonnegative(ctx, u)? || !nonnegative(ctx, v)? {
            return Ok(None);
        }
        Ok(Some(ctx.add(ctx.power(u, half)?, ctx.power(v, half)?)?))
    };
    if let Some(candidate) = check(&r)? {
        return Ok(Some(candidate));
    }
    if let Some((&key, q)) = a.iter().find(|(key, _)| **key != 1)
        && let Some(c) = target.get(&key)
    {
        let rational = c.multiply(&q.reciprocal()?, ctx.run())?;
        return check(&Form::from([(1, rational)]));
    }
    Ok(None)
}

fn nonnegative(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(area(ctx, e, 48)?.is_some_and(|b| {
        b.imaginary_lower.is_zero() && b.imaginary_upper.is_zero() && b.real_lower >= Rational::ZERO
    }))
}
