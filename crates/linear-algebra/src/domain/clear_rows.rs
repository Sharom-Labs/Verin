//! Bring a square rational-function system into the polynomial entry
//! domain. A structural common denominator per row clears both A and B;
//! on the original domain `(D A) X = D B` and `A X = B` are equivalent.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Integer, NodeView, Value};

use crate::matrix::{Dense, split_guards};

type Factors = Vec<(Expr, i64)>;

fn factors(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Vec<Expr>, Factors)>, Error> {
    let parts = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == F::Multiply.id() => arguments,
        _ => std::slice::from_ref(&e),
    };
    let mut top = Vec::with_capacity(parts.len());
    let mut bottom = Vec::new();
    for &part in parts {
        ctx.check()?;
        if let NodeView::Call {
            function,
            arguments: &[base, exponent],
        } = ctx.view(part)?
            && function == F::Power.id()
            && let NodeView::Integer(exponent) = ctx.view(exponent)?
            && exponent.is_negative()
        {
            let Some(power) = exponent
                .to_i64()
                .and_then(i64::checked_neg)
                .filter(|&n| n <= 64)
            else {
                return Ok(None);
            };
            if !include_power(ctx, &mut bottom, base, power)? {
                return Ok(None);
            }
        } else {
            top.push(part);
        }
    }
    Ok(Some((top, bottom)))
}

/// `together` may return a single reciprocal of a product. Keep the
/// product's factors separate so the row takes maximum exponents, not a
/// product of overlapping denominators.
fn include_power(
    ctx: &Ctx<'_>,
    factors: &mut Factors,
    base: Expr,
    power: i64,
) -> Result<bool, Error> {
    let mut pending = vec![(base, power)];
    while let Some((base, power)) = pending.pop() {
        ctx.check()?;
        if let NodeView::Call {
            function,
            arguments,
        } = ctx.view(base)?
        {
            if function == F::Multiply.id() {
                pending.extend(arguments.iter().map(|&factor| (factor, power)));
                continue;
            }
            if function == F::Power.id()
                && let [root, exponent] = *arguments
                && let NodeView::Integer(n) = ctx.view(exponent)?
                && let Some(n) = n.to_i64().filter(|&n| n > 0)
            {
                let Some(power) = power.checked_mul(n).filter(|&n| n <= 64) else {
                    return Ok(false);
                };
                pending.push((root, power));
                continue;
            }
        }
        if let Some((_, exponent)) = factors.iter_mut().find(|(factor, _)| *factor == base) {
            *exponent += power;
            if *exponent > 64 {
                return Ok(false);
            }
        } else {
            factors.push((base, power));
        }
    }
    Ok(true)
}

pub(crate) fn clear(
    ctx: &Ctx<'_>,
    matrix: &Dense,
    right: &Dense,
) -> Result<Option<(Dense, Dense, Vec<Expr>)>, Error> {
    let Some(together) = ctx.operation("together") else {
        return Ok(None);
    };
    let mut left = matrix.clone();
    let mut rhs = right.clone();
    let mut guards = Vec::new();
    let mut changed = false;
    for row in 0..matrix.rows {
        ctx.check()?;
        let start = row * matrix.columns;
        let rhs_start = row * right.columns;
        let entries = left.entries[start..start + matrix.columns]
            .iter_mut()
            .chain(&mut rhs.entries[rhs_start..rhs_start + right.columns]);
        let mut forms = Vec::with_capacity(matrix.columns + right.columns);
        let mut common = Factors::new();
        for entry in entries {
            if ctx.may_be_infinite(*entry)? {
                return Ok(None);
            }
            let Value::Expr(combined) = ctx.call(together, &[Value::Expr(*entry)])? else {
                return Ok(None);
            };
            let (value, more) = split_guards(ctx, ctx.force(combined)?)?;
            let Some((top, bottom)) = factors(ctx, value)? else {
                return Ok(None);
            };
            changed |= value != *entry || !bottom.is_empty() || !more.is_empty();
            guards.extend(more);
            for &(base, power) in &bottom {
                if let Some((_, count)) = common.iter_mut().find(|(b, _)| *b == base) {
                    *count = (*count).max(power);
                } else {
                    common.push((base, power));
                    let zero = ctx.integer(Integer::ZERO)?;
                    guards.push(ctx.construct_builtin(F::NotEqual, &[base, zero])?);
                }
            }
            forms.push((entry, top, bottom));
        }
        for (entry, mut top, bottom) in forms {
            ctx.check()?;
            for &(base, power) in &common {
                let own = bottom
                    .iter()
                    .find(|(b, _)| *b == base)
                    .map_or(0, |&(_, p)| p);
                match power - own {
                    0 => (),
                    1 => top.push(base),
                    n => top.push(ctx.power(base, ctx.integer(Integer::from_i64(n))?)?),
                }
            }
            *entry = match top.as_slice() {
                [] => ctx.integer(Integer::ONE)?,
                [value] => *value,
                _ => ctx.construct_builtin(F::Multiply, &top)?,
            };
        }
    }
    if !changed {
        return Ok(None);
    }
    // The row multipliers must be nonzero even when none of their factors
    // appear in the answer. `together` also guards nested reciprocals.
    let mut source = matrix.entries.clone();
    source.extend_from_slice(&right.entries);
    guards.extend(verin_core_functions::generator_guards(ctx, &source, &[])?);
    Ok(Some((left, rhs, guards)))
}
