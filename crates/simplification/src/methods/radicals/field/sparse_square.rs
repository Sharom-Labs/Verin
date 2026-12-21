//! Recover positive sparse squares in the square-class basis. The fast
//! path needs distinct cross-term classes, not independent generators.

use std::collections::BTreeSet;

use verin_kernel::{Ctx, Error, Expr, Rational};

use super::{Form, MAX_RADICAND, add, gcd, integer, number, square_free};
use crate::rewrite::{factor_slice, power_parts, sum};

const MAX_WIDTH: usize = 32;

pub(in crate::methods::radicals) fn recover(
    ctx: &Ctx<'_>,
    terms: &[Expr],
    half: Expr,
) -> Result<Option<Expr>, Error> {
    if !(7..=1 + MAX_WIDTH * (MAX_WIDTH - 1) / 2).contains(&terms.len()) {
        return Ok(None);
    }
    let mut form = Form::new();
    for &term in terms {
        ctx.check()?;
        if let Some(q) = number(ctx, term)? {
            add(ctx, &mut form, 1, q)?;
            continue;
        }
        let (coefficient, root) = match *factor_slice(ctx, &term)? {
            [root] => (Rational::ONE, root),
            [a, b] => match (number(ctx, a)?, number(ctx, b)?) {
                (Some(q), None) => (q, b),
                (None, Some(q)) => (q, a),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        if coefficient.signum() <= 0
            || coefficient
                .numerator()
                .bit_length()
                .max(coefficient.denominator().bit_length())
                > 256
        {
            return Ok(None);
        }
        let (base, exponent) = power_parts(ctx, root)?;
        if exponent != Some(half) {
            return Ok(None);
        }
        let Some(q) = number(ctx, base)? else {
            return Ok(None);
        };
        let (Some(n), Some(d)) = (
            q.numerator().to_i64().and_then(|n| u64::try_from(n).ok()),
            q.denominator().to_i64().map(|d| d as u64),
        ) else {
            return Ok(None);
        };
        let Some(literal) = n.checked_mul(d).filter(|n| (1..=MAX_RADICAND).contains(n)) else {
            return Ok(None);
        };
        let (scale, key) = square_free(literal);
        let scale = Rational::from_i128_ratio(i128::from(scale), i128::from(d))?;
        add(
            ctx,
            &mut form,
            key,
            coefficient.multiply(&scale, ctx.run())?,
        )?;
    }
    let Some(diagonal) = form.remove(&1).filter(|q| q.signum() > 0) else {
        return Ok(None);
    };
    let Some(width) = (4..=MAX_WIDTH).find(|n| n * (n - 1) / 2 == form.len()) else {
        return Ok(None);
    };
    let anchor = *form.first_key_value().unwrap().0;
    // Divide the prospective root by one of its terms. Ratios then have
    // classes 1 and a subset of the input classes. The smallest cross-term
    // class must occur as a ratio for at least one choice of origin.
    let mut work = 32_768usize;
    for &second in form.keys().filter(|&&key| key != anchor) {
        ctx.check()?;
        let cross = class_product(anchor, second);
        if !form.contains_key(&cross) {
            continue;
        }
        let mut ratios = vec![1, anchor, second];
        let mut used = BTreeSet::from([anchor, second, cross]);
        for &next in form.keys() {
            if used.contains(&next) {
                continue;
            }
            let Some(left) = work.checked_sub(ratios.len()) else {
                return Ok(None);
            };
            work = left;
            let edges = ratios.iter().map(|&key| class_product(key, next));
            if edges
                .clone()
                .all(|key| !used.contains(&key) && form.contains_key(&key))
            {
                used.extend(edges);
                ratios.push(next);
                if ratios.len() == width {
                    break;
                }
            }
        }
        if ratios.len() != width {
            continue;
        }
        // Root = sqrt(a) * sum_i q_i sqrt(d_i), with d_0=q_0=1.
        // c_i=2a*q_i and c_ij=2a*q_i*q_j*gcd(d_i,d_j).
        let run = ctx.run();
        let twice_a = form[&anchor]
            .multiply(&form[&second], run)?
            .multiply(&integer(gcd(anchor, second)), run)?
            .multiply(&form[&cross].reciprocal()?, run)?;
        let a = twice_a.multiply(&Rational::from_i128_ratio(1, 2)?, run)?;
        let inverse = twice_a.reciprocal()?;
        let mut squares = vec![a.clone()];
        let mut diagonal_sum = a.clone();
        for &d in &ratios[1..] {
            let q = form[&d].multiply(&inverse, run)?;
            let square = q
                .multiply(&q, run)?
                .multiply(&integer(d), run)?
                .multiply(&a, run)?;
            diagonal_sum = diagonal_sum.add(&square, run)?;
            squares.push(square);
        }
        if diagonal_sum != diagonal {
            continue;
        }
        let mut output = Vec::with_capacity(width);
        for square in squares {
            output.push(ctx.power(ctx.rational(square)?, half)?);
        }
        // The independent checker squares the proposed root, including
        // every cross coefficient. A failed support search proves nothing.
        return Ok(Some(sum(ctx, &output)?));
    }
    Ok(None)
}

fn class_product(a: u64, b: u64) -> u64 {
    let g = gcd(a, b);
    (a / g) * (b / g)
}
