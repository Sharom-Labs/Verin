//! Fixed-shape contractions for the `trig` umbrella. They are separate from
//! Fu so selecting the circular-only method does not rewrite hyperbolics.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FunctionId, NodeView};

use super::Tools;
use crate::rewrite::{Rewrite, argument_of, factors, integer, power_parts, sign, small_integer};

pub(super) fn applies(
    tools: &Tools<'_, '_>,
    head: FunctionId,
    args: &[Expr],
) -> Result<bool, Error> {
    if head != B::Add.id() {
        return Ok(false);
    }
    let ctx = tools.ctx;
    Ok(match args {
        [a, b] => {
            let wave =
                |id| Some(id) == tools.sinh || Some(id) == tools.cosh || Some(id) == tools.tanh;
            let mut found = false;
            for &term in [a, b] {
                let NodeView::Call {
                    function,
                    arguments,
                } = ctx.view(term)?
                else {
                    continue;
                };
                if wave(function) {
                    found = true;
                    break;
                }
                if function == B::Multiply.id() {
                    for (i, &factor) in arguments.iter().enumerate() {
                        super::checkpoint(ctx, i)?;
                        if matches!(ctx.view(factor)?, NodeView::Call { function, .. }
                            if wave(function))
                        {
                            found = true;
                            break;
                        }
                    }
                }
            }
            found
        }
        [_, _, _] => args
            .iter()
            .any(|&t| matches!(ctx.view(t), Ok(NodeView::Integer(n)) if n.to_i64() == Some(1))),
        _ => false,
    })
}

fn quadruple(ctx: &Ctx<'_>, terms: &[Expr]) -> Result<Option<Expr>, Error> {
    let (mut square, mut fourth) = (None, None);
    for &term in terms {
        if small_integer(ctx, term)? == Some(1) {
            continue;
        }
        let parts = factors(ctx, term)?;
        let &[a, b] = parts.as_slice() else {
            return Ok(None);
        };
        let (factor, power) = if let Some(n) = small_integer(ctx, a)? {
            (n, b)
        } else if let Some(n) = small_integer(ctx, b)? {
            (n, a)
        } else {
            return Ok(None);
        };
        let (base, Some(exponent)) = power_parts(ctx, power)? else {
            return Ok(None);
        };
        let Some(u) = argument_of(ctx, base, B::Cos.id())? else {
            return Ok(None);
        };
        match (factor, small_integer(ctx, exponent)?) {
            (-8, Some(2)) => square = Some(u),
            (8, Some(4)) => fourth = Some(u),
            _ => return Ok(None),
        }
    }
    let Some(u) = square.filter(|&u| Some(u) == fourth) else {
        return Ok(None);
    };
    if !sign(ctx, u)?.real {
        return Ok(None);
    }
    Ok(Some(ctx.construct_builtin(
        B::Cos,
        &[ctx.multiply(integer(ctx, 4)?, u)?],
    )?))
}

fn hyperbolic(tools: &Tools<'_, '_>, a: Expr, b: Expr) -> Result<Option<Expr>, Error> {
    let (Some(sinh), Some(cosh)) = (tools.sinh, tools.cosh) else {
        return Ok(None);
    };
    let ctx = tools.ctx;
    let read = |e| -> Result<(bool, Expr, Option<Expr>), Error> {
        let mut parts = factors(ctx, e)?;
        let mut negative = false;
        for i in 0..parts.len() {
            if small_integer(ctx, parts[i])? == Some(-1) {
                parts.remove(i);
                negative = true;
                break;
            }
        }
        Ok(match *parts.as_slice() {
            [e] => (negative, e, None),
            [e, f] => (negative, e, Some(f)),
            _ => (false, e, None),
        })
    };
    let pair = |a, b| -> Result<Option<(Expr, Expr)>, Error> {
        for (u, v) in [(a, b), (b, a)] {
            if let (Some(x), Some(y)) = (argument_of(ctx, u, sinh)?, argument_of(ctx, v, cosh)?) {
                return Ok(Some((x, y)));
            }
        }
        Ok(None)
    };
    for (a, b) in [(a, b), (b, a)] {
        let (negative, base, other) = read(b)?;
        if let Some(x) = argument_of(ctx, base, sinh)?
            && other.is_none()
            && sign(ctx, x)?.real
        {
            if !negative && argument_of(ctx, a, cosh)? == Some(x) {
                return Ok(Some(ctx.construct_builtin(B::Exp, &[x])?));
            }
            if negative && argument_of(ctx, a, B::Exp.id())? == Some(x) {
                return Ok(Some(ctx.construct(cosh, &[x])?));
            }
        }
        if let Some(factor) = other
            && let (false, left, Some(right)) = read(a)?
            && let (Some((x, y)), Some((u, v))) = (pair(left, right)?, pair(base, factor)?)
            && x == v
            && y == u
            && sign(ctx, x)?.real
            && sign(ctx, y)?.real
        {
            let y = if negative {
                ctx.multiply(integer(ctx, -1)?, y)?
            } else {
                y
            };
            return Ok(Some(ctx.construct(sinh, &[ctx.add(x, y)?])?));
        }
        // cosh(x+y) - cosh(x)cosh(y), with the same two real angles.
        if let Some(u) = argument_of(ctx, a, cosh)?
            && negative
            && let Some(factor) = other
            && let (Some(x), Some(y)) = (
                argument_of(ctx, base, cosh)?,
                argument_of(ctx, factor, cosh)?,
            )
            && sign(ctx, x)?.real
            && sign(ctx, y)?.real
            && ctx.add(x, y)? == u
        {
            return Ok(Some(ctx.multiply(
                ctx.construct(sinh, &[x])?,
                ctx.construct(sinh, &[y])?,
            )?));
        }
    }
    Ok(None)
}

pub(super) fn simplify(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    _: bool,
) -> Result<Option<Rewrite>, Error> {
    let NodeView::Call { arguments, .. } = tools.ctx.view(node)? else {
        return Ok(None);
    };
    let output = match *arguments {
        [a, b] => {
            let candidates = [
                hyperbolic(tools, a, b)?,
                super::hyperbolic::products(tools, a, b)?,
                super::hyperbolic::tangent(tools, a, b)?,
            ];
            let mut best = None;
            for candidate in candidates.into_iter().flatten() {
                let size = tools.size(candidate)?;
                if best.is_none_or(|(prior, _)| size < prior) {
                    best = Some((size, candidate));
                }
            }
            best.map(|(_, candidate)| candidate)
        }
        [_, _, _] => quadruple(tools.ctx, arguments)?,
        _ => None,
    };
    if let Some(output) = output
        && tools.size(output)? < tools.size(node)?
    {
        return Ok(Some(Rewrite::new(output, &[])));
    }
    Ok(None)
}
