//! Split a common denominator when each summand cancels a different
//! factor. Doing this before generic cancellation can avoid repeating
//! large opaque atoms in both halves of the fraction.

use verin_kernel::{BuiltinFunction as B, Error, Expr};

use super::Tools;
use crate::rewrite::{
    Rewrite, arguments_of, factor_slice, integer, power_parts, product, small_integer, sum,
};

pub(super) fn separate(
    tools: &mut Tools<'_, '_>,
    input: Expr,
    factors: &[Expr],
) -> Result<Option<Rewrite>, Error> {
    if !(2..=12).contains(&factors.len()) {
        return Ok(None);
    }
    let ctx = tools.ctx;
    let mut numerator = None;
    let mut poles = Vec::new();
    let mut common = Vec::new();
    for &factor in factors {
        if numerator.is_none()
            && let Some(terms) = arguments_of(ctx, factor, B::Add.id())?
            && (2..=8).contains(&terms.len())
        {
            numerator = Some(terms);
            continue;
        }
        let (base, exponent) = power_parts(ctx, factor)?;
        if let Some(exponent) = exponent
            && small_integer(ctx, exponent)? == Some(-1)
        {
            poles.extend_from_slice(factor_slice(ctx, &base)?);
        } else {
            common.push(factor);
        }
    }
    let Some(terms) = numerator else {
        return Ok(None);
    };
    if !(2..=8).contains(&poles.len()) {
        return Ok(None);
    }
    let mut seen = 0_usize;
    let mut rest = 0_usize;
    let mut splits = Vec::with_capacity(terms.len());
    for term in terms {
        let parts = factor_slice(ctx, term)?;
        let mut remaining = Vec::new();
        let mut cancelled = 0_usize;
        for &part in parts {
            if let Some((i, _)) = poles
                .iter()
                .enumerate()
                .find(|(i, pole)| **pole == part && cancelled & (1 << i) == 0)
            {
                cancelled |= 1 << i;
            } else {
                remaining.push(part);
            }
        }
        if cancelled == 0 {
            return Ok(None);
        }
        seen |= cancelled;
        rest |= !cancelled;
        // Record the surviving reciprocal pattern before constructing
        // terms. Like denominators share a numerator, even if a factor
        // shared across *other* groups would be collected first.
        splits.push((cancelled, product(ctx, &remaining)?));
    }
    // The untouched factors may be kept outside the sum. A factor that
    // cancels in every term is handled by the ordinary guarded cancel.
    if seen.count_ones() < 2 || seen & !rest != 0 {
        return Ok(None);
    }
    let minus = integer(ctx, -1)?;
    let mut groups: Vec<(usize, Vec<Expr>)> = Vec::new();
    for (cancelled, numerator) in splits {
        if let Some((_, terms)) = groups.iter_mut().find(|(mask, _)| *mask == cancelled) {
            terms.push(numerator);
        } else {
            groups.push((cancelled, vec![numerator]));
        }
    }
    let mut local = Vec::with_capacity(groups.len());
    for (cancelled, numerators) in groups {
        let mut remaining = vec![sum(ctx, &numerators)?];
        for (i, &pole) in poles.iter().enumerate() {
            if seen & (1 << i) != 0 && cancelled & (1 << i) == 0 {
                remaining.push(ctx.power(pole, minus)?);
            }
        }
        local.push(product(ctx, &remaining)?);
    }
    for (i, &pole) in poles.iter().enumerate() {
        if seen & (1 << i) == 0 {
            common.push(ctx.power(pole, minus)?);
        }
    }
    common.push(sum(ctx, &local)?);
    let output = product(ctx, &common)?;
    if tools.size(output)? < tools.size(input)?
        && verin_checking::exact_simplification(ctx, input, output)?
    {
        return Ok(Some(Rewrite::new(output, &[])));
    }
    Ok(None)
}
