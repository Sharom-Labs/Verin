//! Align powers of a positive rational base with a symbolic exponent
//! plus an integral offset. Read `q^(u+n)` as `q^n q^u` in arithmetic,
//! without assuming a sign or filling a hole in the exponent.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, Integer, NodeView};

fn split(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Expr>, Error> {
    let NodeView::Call {
        function,
        arguments: [base, exponent],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if function != B::Power.id() {
        return Ok(None);
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(*exponent)?
    else {
        return Ok(None);
    };
    if function != B::Add.id() || arguments.len() > 8 {
        return Ok(None);
    }
    let positive = match ctx.view(*base)? {
        NodeView::Integer(n) => n.signum() > 0 && n.bit_length() <= 32,
        NodeView::Rational(q) => {
            q.signum() > 0 && q.numerator().bit_length().max(q.denominator().bit_length()) <= 32
        }
        _ => false,
    };
    if !positive {
        return Ok(None);
    }
    let mut offset = 0i64;
    let mut rest = Vec::new();
    for &part in arguments {
        if let NodeView::Integer(n) = ctx.view(part)? {
            let Some(n) = n.to_i64().filter(|n| n.unsigned_abs() <= 16) else {
                return Ok(None);
            };
            offset += n;
        } else {
            if !ctx.facts(part)?.is_finite_scalar() {
                return Ok(None);
            }
            rest.push(part);
        }
    }
    if offset == 0 || offset.unsigned_abs() > 16 || rest.is_empty() {
        return Ok(None);
    }
    let rest = match rest.as_slice() {
        [part] => *part,
        _ => ctx.construct_builtin(B::Add, &rest)?,
    };
    let factor = ctx.power(*base, ctx.integer(Integer::from_i64(offset))?)?;
    Ok(Some(ctx.multiply(factor, ctx.power(*base, rest)?)?))
}

fn lower(ctx: &Ctx<'_>, e: Expr, nodes: &mut u8) -> Result<Expr, Error> {
    let Some(rest) = nodes.checked_sub(1) else {
        return Ok(e);
    };
    *nodes = rest;
    if let NodeView::Guarded { value, conditions } = ctx.view(e)? {
        let updated = lower(ctx, value, nodes)?;
        return if value == updated {
            Ok(e)
        } else {
            ctx.guarded(updated, conditions)
        };
    }
    if let Some(expanded) = split(ctx, e)? {
        return Ok(expanded);
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(e);
    };
    if arguments.len() > 24
        || (function != B::Add.id()
            && function != B::Multiply.id()
            && !(function == B::Power.id()
                && super::reading::integer_exponent(ctx, arguments)?.is_some_and(|n| n != 0)))
    {
        return Ok(e);
    }
    let mut updated: Option<Vec<Expr>> = None;
    for (i, &a) in arguments.iter().enumerate() {
        let b = lower(ctx, a, nodes)?;
        if let Some(args) = &mut updated {
            args.push(b);
        } else if a != b {
            let mut args = Vec::with_capacity(arguments.len());
            args.extend_from_slice(&arguments[..i]);
            args.push(b);
            updated = Some(args);
        }
    }
    match updated {
        Some(args) => ctx.construct(function, &args),
        None => Ok(e),
    }
}

pub(in crate::checkers) fn proposal(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Expr>, Error> {
    match lower(ctx, e, &mut 96) {
        Ok(value) => Ok((value != e).then_some(value)),
        Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => Ok(None),
        Err(error) => Err(error),
    }
}

pub(in crate::checkers) fn identity(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<bool, Error> {
    let l = proposal(ctx, a)?;
    let r = proposal(ctx, b)?;
    if l.is_none() && r.is_none() {
        return Ok(false);
    }
    super::exact_identity(ctx, l.unwrap_or(a), r.unwrap_or(b))
}
