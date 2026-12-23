//! Divide an affine numerator by a monic affine denominator without
//! expanding the other variables. Keep the remainder over the same pole.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView};

use super::Tools;
use crate::rewrite::{Rewrite, arguments_of, integer, power_parts, product, small_integer, sum};

pub(super) fn separate(
    tools: &mut Tools<'_, '_>,
    input: Expr,
    factors: &[Expr],
) -> Result<Option<Rewrite>, Error> {
    let [first, second] = factors else {
        return Ok(None);
    };
    let ctx = tools.ctx;
    for (inverse, numerator) in [(*first, *second), (*second, *first)] {
        let (denominator, Some(exponent)) = power_parts(ctx, inverse)? else {
            continue;
        };
        if small_integer(ctx, exponent)? != Some(-1) {
            continue;
        }
        let Some(terms) = arguments_of(ctx, denominator, B::Add.id())?
            .filter(|terms| (2..=6).contains(&terms.len()))
        else {
            continue;
        };
        if !arguments_of(ctx, numerator, B::Add.id())?
            .is_some_and(|terms| (2..=12).contains(&terms.len()))
        {
            continue;
        }
        for (i, &variable) in terms.iter().enumerate() {
            if !matches!(ctx.view(variable)?, NodeView::Symbol(_))
                || !ctx.facts(variable)?.is_finite_scalar()
            {
                continue;
            }
            let offset = sum(ctx, &[&terms[..i], &terms[i + 1..]].concat())?;
            let zero = integer(ctx, 0)?;
            let mut remaining = 128;
            if !matches!(
                affine(ctx, offset, variable, zero, &mut remaining)?,
                Some(Affine {
                    coefficient: None,
                    ..
                })
            ) {
                continue;
            }
            let pole = ctx.multiply(integer(ctx, -1)?, offset)?;
            let Some(Affine {
                coefficient: Some(quotient),
                value: remainder,
            }) = affine(ctx, numerator, variable, pole, &mut remaining)?
            else {
                continue;
            };
            // The checker independently compares the fractions and their
            // domains, including the case of a vanishing remainder.
            let output = ctx.add(quotient, ctx.multiply(remainder, inverse)?)?;
            if tools.size(output)? < tools.size(input)?
                && verin_checking::exact_simplification(ctx, input, output)?
            {
                return Ok(Some(Rewrite::new(output, &[])));
            }
        }
    }
    Ok(None)
}

/// `e = coefficient * (x-pole) + value`, with coefficient and value
/// independent of `x`. `None` means the coefficient is structurally zero.
struct Affine {
    coefficient: Option<Expr>,
    value: Expr,
}

fn affine(
    ctx: &Ctx<'_>,
    e: Expr,
    x: Expr,
    pole: Expr,
    remaining: &mut usize,
) -> Result<Option<Affine>, Error> {
    let Some(left) = remaining.checked_sub(1) else {
        return Ok(None);
    };
    *remaining = left;
    let constant = || {
        Ok(Some(Affine {
            coefficient: None,
            value: e,
        }))
    };
    if e == x {
        return Ok(Some(Affine {
            coefficient: Some(integer(ctx, 1)?),
            value: pole,
        }));
    }
    match ctx.view(e)? {
        NodeView::Integer(_) | NodeView::Rational(_) => constant(),
        NodeView::Symbol(_) if ctx.facts(e)?.is_finite_scalar() => constant(),
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            let add = function == B::Add.id();
            let mut values = Vec::with_capacity(arguments.len());
            let mut slope = Vec::new();
            for (i, &arg) in arguments.iter().enumerate() {
                let Some(Affine { coefficient, value }) = affine(ctx, arg, x, pole, remaining)?
                else {
                    return Ok(None);
                };
                if let Some(coefficient) = coefficient {
                    if !add && !slope.is_empty() {
                        return Ok(None);
                    }
                    slope.push((i, coefficient));
                }
                values.push(value);
            }
            if slope.is_empty() {
                return constant();
            }
            if add {
                let slope: Vec<_> = slope.into_iter().map(|(_, c)| c).collect();
                Ok(Some(Affine {
                    coefficient: Some(sum(ctx, &slope)?),
                    value: sum(ctx, &values)?,
                }))
            } else {
                let value = product(ctx, &values)?;
                let (i, coefficient) = slope[0];
                values[i] = coefficient;
                Ok(Some(Affine {
                    coefficient: Some(product(ctx, &values)?),
                    value,
                }))
            }
        }
        NodeView::Call {
            function,
            arguments: [base, n],
        } if function == B::Power.id()
            && small_integer(ctx, *n)?.is_some_and(|n| (1..=8).contains(&n)) =>
        {
            if matches!(
                affine(ctx, *base, x, pole, remaining)?,
                Some(Affine {
                    coefficient: None,
                    ..
                })
            ) {
                return constant();
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}
