//! Local quotients at already split poles. For the pole a/b, put t=x-a/b.
//! Each other monic factor x-c/d is (ad-bc+bd*t)/(bd). Form the
//! numerator of the denominator's Taylor jet over Z, with a balanced
//! product tree, then perform just the short series division over Q.

use std::collections::BTreeMap;

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, Integer, Rational};
use verin_polynomials::RationalPolynomial;

use crate::convert::sum;

const MAX_ORDER: u32 = 32;

pub(super) fn proper(
    ctx: &Ctx<'_>,
    numerator: &RationalPolynomial,
    variable: Expr,
    scale: &Rational,
    roots: &[Rational],
    orders: &[u32],
) -> Result<Option<(Expr, Vec<Expr>)>, Error> {
    let run = ctx.run();
    let mut grouped = BTreeMap::new();
    for (root, &order) in roots.iter().zip(orders) {
        ctx.check()?;
        let total = grouped.entry(root).or_insert(0u32);
        *total += order;
        if *total > MAX_ORDER {
            return Ok(None);
        }
    }
    let poles: Vec<_> = grouped.into_iter().collect();
    let degree: u32 = poles.iter().map(|&(_, order)| order).sum();
    let mut denominators = Integer::ONE;
    for &(root, order) in &poles {
        denominators = denominators.multiply(&root.denominator().power(order, run)?, run)?;
    }
    let mut terms = Vec::new();
    let mut guards = Vec::new();
    for (i, &(root, order)) in poles.iter().enumerate() {
        ctx.check()?;
        let other = degree - order;
        let width = order as usize;
        let jet = product(ctx, root, &poles[..i], width)?;
        let jet = multiply(
            ctx,
            &jet,
            &product(ctx, root, &poles[i + 1..], width)?,
            width,
        )?;
        let b = root.denominator();
        let denominator_scale = denominators
            .divide_floor(&b.power(order, run)?, run)?
            .0
            .multiply(&b.power(other, run)?, run)?;
        let normalizer =
            Rational::new(denominator_scale, jet[0].clone(), run)?.divide(scale, run)?;
        let ratios: Vec<_> = jet[1..]
            .iter()
            .map(|c| Rational::new(c.clone(), jet[0].clone(), run))
            .collect::<Result<_, _>>()?;
        let mut p = vec![Rational::ZERO; width];
        for coefficient in numerator.coefficients().iter().rev() {
            ctx.check()?;
            for k in (1..width).rev() {
                p[k] = p[k].multiply(root, run)?.add(&p[k - 1], run)?;
            }
            p[0] = p[0].multiply(root, run)?.add(coefficient, run)?;
        }
        let pole = ctx.rational(root.clone())?;
        let base = ctx.add(
            variable,
            ctx.multiply(ctx.integer(Integer::from_i64(-1))?, pole)?,
        )?;
        let start = terms.len();
        for k in 0..width {
            ctx.check()?;
            let mut a = p[k].multiply(&normalizer, run)?;
            for (j, ratio) in ratios.iter().take(k).enumerate() {
                a = a.subtract(&p[k - 1 - j].multiply(ratio, run)?, run)?;
            }
            if !a.is_zero() {
                let power = ctx.integer(Integer::from_i64(k as i64 - i64::from(order)))?;
                terms.push(ctx.multiply(ctx.rational(a.clone())?, ctx.power(base, power)?)?);
            }
            p[k] = a;
        }
        if terms.len() == start {
            guards.push(ctx.construct_builtin(B::NotEqual, &[variable, pole])?);
        }
    }
    Ok(Some((sum(ctx, &terms)?, guards)))
}

fn product(
    ctx: &Ctx<'_>,
    root: &Rational,
    poles: &[(&Rational, u32)],
    width: usize,
) -> Result<Vec<Integer>, Error> {
    let run = ctx.run();
    ctx.check()?;
    match poles {
        [] => Ok(vec![Integer::ONE]),
        [(r, order)] => {
            let gap = root
                .numerator()
                .multiply(r.denominator(), run)?
                .subtract(&r.numerator().multiply(root.denominator(), run)?);
            if width == 1 {
                return Ok(vec![gap.power(*order, run)?]);
            }
            let slope = root.denominator().multiply(r.denominator(), run)?;
            let mut factor = vec![gap, slope];
            let mut result = vec![Integer::ONE];
            let mut remaining = *order;
            while remaining > 0 {
                if remaining % 2 == 1 {
                    result = multiply(ctx, &result, &factor, width)?;
                }
                remaining /= 2;
                if remaining > 0 {
                    factor = multiply(ctx, &factor, &factor, width)?;
                }
            }
            Ok(result)
        }
        _ => {
            let (left, right) = poles.split_at(poles.len() / 2);
            multiply(
                ctx,
                &product(ctx, root, left, width)?,
                &product(ctx, root, right, width)?,
                width,
            )
        }
    }
}

fn multiply(
    ctx: &Ctx<'_>,
    a: &[Integer],
    b: &[Integer],
    width: usize,
) -> Result<Vec<Integer>, Error> {
    let run = ctx.run();
    let mut result = vec![Integer::ZERO; width.min(a.len() + b.len() - 1)];
    for (i, a) in a.iter().enumerate() {
        for (c, b) in result[i..].iter_mut().zip(b) {
            *c = c.add(&a.multiply(b, run)?);
        }
    }
    Ok(result)
}
