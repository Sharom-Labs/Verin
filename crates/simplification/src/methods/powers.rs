//! `powers.combine` and `powers.denest`, each only where it is valid.

use verin_kernel::{BuiltinFunction, Error, Expr};

use super::Tools;
use crate::rewrite::{
    Rewrite, argument_of, arguments_of, power_parts, product, sign, small_integer, sum,
};

/// In a product: `exp(a)^m·exp(b)^n` to `exp(m·a + n·b)` for integers
/// `m`, `n` (always valid); `x^a·y^a` to `(x·y)^a` when `x` and `y` are
/// nonnegative reals.
pub(crate) fn combine(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    _root: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let Some(parts) = arguments_of(ctx, node, BuiltinFunction::Multiply.id())? else {
        return Ok(None);
    };
    let mut candidates = Vec::new();
    // Gather only actual exponentials; ordinary products need no temporary
    // argument lists and a lone exponential has nothing to combine with.
    let mut exponentials = Vec::new();
    for (position, &factor) in parts.iter().enumerate() {
        super::checkpoint(ctx, position)?;
        let (base, exponent) = power_parts(ctx, factor)?;
        if let Some(a) = argument_of(ctx, base, BuiltinFunction::Exp.id())? {
            let multiple = match exponent {
                Some(e) => small_integer(ctx, e)?,
                None => Some(1),
            };
            if let Some(m) = multiple {
                exponentials.push((position, a, m));
            }
        }
    }
    if exponentials.len() >= 2 {
        let mut rest = Vec::with_capacity(parts.len() - exponentials.len() + 1);
        let mut exponents = Vec::with_capacity(exponentials.len());
        let mut previous = 0;
        for (i, (position, a, m)) in exponentials.into_iter().enumerate() {
            super::checkpoint(ctx, i)?;
            rest.extend_from_slice(&parts[previous..position]);
            exponents.push(ctx.multiply(crate::rewrite::integer(ctx, m)?, a)?);
            previous = position + 1;
        }
        rest.extend_from_slice(&parts[previous..]);
        let exponent = sum(ctx, &exponents)?;
        rest.push(ctx.construct_builtin(BuiltinFunction::Exp, &[exponent])?);
        candidates.push(Rewrite::new(
            product(ctx, &rest)?,
            &["Verin.Rules.simplifyExpAdd"],
        ));
    }
    // A common exponent over nonnegative real bases.
    for (i, &first) in parts.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        let (x, Some(a)) = power_parts(ctx, first)? else {
            continue;
        };
        if small_integer(ctx, a)?.is_some() || !sign(ctx, x)?.nonnegative {
            continue;
        }
        let mut bases = vec![x];
        let mut others = Vec::new();
        for (j, &other) in parts.iter().enumerate() {
            super::checkpoint(ctx, j)?;
            if j == i {
                continue;
            }
            match power_parts(ctx, other)? {
                (y, Some(b)) if b == a && sign(ctx, y)?.nonnegative && j > i => bases.push(y),
                _ => others.push(other),
            }
        }
        if bases.len() >= 2 {
            let conditions = bases
                .iter()
                .map(|&b| {
                    crate::rewrite::relation(
                        ctx,
                        BuiltinFunction::GreaterOrEqual,
                        b,
                        crate::rewrite::integer(ctx, 0)?,
                    )
                })
                .collect::<Result<Vec<_>, Error>>()?;
            others.push(ctx.power(product(ctx, &bases)?, a)?);
            candidates.push(
                Rewrite::new(
                    product(ctx, &others)?,
                    &["Verin.Rules.simplifyMultiplyPower"],
                )
                .with_conditions(conditions),
            );
            break;
        }
    }
    tools.best(node, candidates)
}

/// `(x^a)^b` to `x^(a·b)` for a positive real `x` and a real `a`, and
/// `(x²)^(1/2)` to `|x|` for a real `x`.
pub(crate) fn denest(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    _root: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let (outer, Some(b)) = power_parts(ctx, node)? else {
        return Ok(None);
    };
    let (x, Some(a)) = power_parts(ctx, outer)? else {
        return Ok(None);
    };
    let x_sign = sign(ctx, x)?;
    let mut candidates = Vec::new();
    if x_sign.positive && sign(ctx, a)?.real {
        let zero = crate::rewrite::integer(ctx, 0)?;
        let condition = crate::rewrite::relation(ctx, BuiltinFunction::Greater, x, zero)?;
        candidates.push(
            Rewrite::new(
                ctx.power(x, ctx.multiply(a, b)?)?,
                &["Verin.Rules.simplifyPowerPower"],
            )
            .with_conditions(vec![condition]),
        );
    }
    if x_sign.real && small_integer(ctx, a)? == Some(2) && b == crate::rewrite::half(ctx)? {
        let magnitude = ctx.construct_builtin(BuiltinFunction::Magnitude, &[x])?;
        candidates.push(Rewrite::new(
            magnitude,
            &["Verin.Rules.simplifySquareRootSquare"],
        ));
    }
    tools.best(node, candidates)
}
