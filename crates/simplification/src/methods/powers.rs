//! `powers.combine` and `powers.denest`, each only where it is valid.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView, Rational};

use super::Tools;
use crate::rewrite::{
    Rewrite, argument_of, arguments_of, half, integer, is_number, power_parts, product, sign,
    small_integer, sum, terms,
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
    if let Some(list) = arguments_of(ctx, node, BuiltinFunction::Add.id())? {
        return factor_exponentials(tools, node, list);
    }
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
    if let Some(rewrite) = proportional_square_roots(ctx, parts)? {
        candidates.push(rewrite);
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

/// `sqrt(A) sqrt(B) = sqrt(c) A` when `B = c A`, `c > 0`, and
/// `A >= 0`. Recognize proportional binomials without expanding their
/// product (which duplicates both summands and can trigger a factor search).
fn proportional_square_roots(ctx: &Ctx<'_>, parts: &[Expr]) -> Result<Option<Rewrite>, Error> {
    if !(2..=8).contains(&parts.len()) {
        return Ok(None);
    }
    let half = half(ctx)?;
    let mut roots = Vec::new();
    for (i, &part) in parts.iter().enumerate() {
        let (base, exponent) = power_parts(ctx, part)?;
        if exponent == Some(half)
            && let Some(&[a, b]) = arguments_of(ctx, base, BuiltinFunction::Add.id())?
            && is_number(ctx, a)?
            && sign(ctx, a)?.positive
            && ctx.facts(base)?.is_finite_scalar()
            && sign(ctx, base)?.nonnegative
        {
            roots.push((i, base, a, b));
        }
    }
    if roots.len() < 2 {
        return Ok(None);
    }
    let minus = integer(ctx, -1)?;
    for (position, &(i, base, a, b)) in roots.iter().enumerate() {
        for &(j, other, c, d) in &roots[position + 1..] {
            // Prefer an integral scale over its reciprocal when possible.
            for (u, v, a, b, c, d) in [(base, other, a, b, c, d), (other, base, c, d, a, b)] {
                let scale = ctx.multiply(c, ctx.power(a, minus)?)?;
                if !matches!(ctx.view(scale)?, NodeView::Integer(_)) || ctx.multiply(scale, b)? != d
                {
                    continue;
                }
                let mut out = parts.to_vec();
                out[i] = u;
                out[j] = ctx.power(scale, half)?;
                let zero = integer(ctx, 0)?;
                return Ok(Some(
                    Rewrite::new(
                        product(ctx, &out)?,
                        &[
                            "Verin.Rules.simplifyScalarDistribute",
                            "Verin.Rules.simplifyMultiplyPower",
                            "Verin.Rules.simplifySquareRootSquare",
                        ],
                    )
                    .with_conditions(vec![
                        crate::rewrite::relation(ctx, BuiltinFunction::GreaterOrEqual, u, zero)?,
                        crate::rewrite::relation(ctx, BuiltinFunction::GreaterOrEqual, v, zero)?,
                    ]),
                ));
            }
        }
    }
    Ok(None)
}

/// `(x^a)^b` to `x^(a·b)` for a positive real `x` and a real `a`, and
/// Factor exponentials with the same nonconstant part and rational shifts.
/// Use the smallest shift so the residual exponents are nonnegative and
/// one becomes zero. The same cost rule applies as for any other proposal.
fn factor_exponentials(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    list: &[Expr],
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let head = BuiltinFunction::Exp;
    let exp = |x| ctx.construct_builtin(head, &[x]);
    let mut common = None;
    let mut offsets = Vec::new();
    for (i, &term) in list.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        let Some(argument) = argument_of(ctx, term, head.id())? else {
            return Ok(None);
        };
        if !ctx.facts(argument)?.is_finite_scalar() {
            return Ok(None);
        }
        let mut offset = Rational::ZERO;
        let mut body = Vec::new();
        for (j, part) in terms(ctx, argument)?.into_iter().enumerate() {
            super::checkpoint(ctx, j)?;
            match ctx.view(part)? {
                NodeView::Integer(n) => {
                    offset = offset.add(&Rational::from_integer(n.clone()), ctx.run())?;
                }
                NodeView::Rational(q) => offset = offset.add(q, ctx.run())?,
                _ => body.push(part),
            }
        }
        let body = sum(ctx, &body)?;
        if common.replace(body).is_some_and(|prior| prior != body) {
            return Ok(None);
        }
        offsets.push(offset);
    }
    let (Some(common), Some(pivot)) = (common, offsets.iter().min()) else {
        return Ok(None);
    };
    let factor = exp(ctx.add(common, ctx.rational(pivot.clone())?)?)?;
    let mut residuals = Vec::with_capacity(offsets.len());
    for (i, offset) in offsets.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        residuals.push(exp(ctx.rational(offset.subtract(pivot, ctx.run())?)?)?);
    }
    let output = ctx.multiply(factor, sum(ctx, &residuals)?)?;
    tools.best(
        node,
        vec![Rewrite::new(output, &["Verin.Rules.simplifyExpFactorSum"])],
    )
}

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
    if verin_checking::checkers::principal_power_composition(ctx, x, a, b)? {
        return tools.best(
            node,
            vec![Rewrite::new(ctx.power(x, ctx.multiply(a, b)?)?, &[])],
        );
    }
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
