//! Last-resort derivative division. Instead of assuming a tower of
//! independent generators, try one exact subexpression u and require
//! f/u' to stop depending on x once u is replaced. Any remaining guards
//! are obligations on the pullback, not constants of the new field.

use verin_kernel::{
    BuiltinFunction as B, Error, ErrorKind, Expr, IdSet, Integer, NodeView, SymbolOptions, Value,
};
use verin_rewriting::{is_complete, substitute_exact};

use crate::{
    dependence::Dependence,
    operation::{Integrator, Method},
};

fn candidates(i: &Integrator<'_, '_>, e: Expr) -> Result<Vec<Expr>, Error> {
    let ctx = i.ctx;
    let mut seen = IdSet::default();
    let mut dep = Dependence::new(i.variable);
    let mut stack = vec![e];
    let mut result = Vec::new();
    let waves = [
        "tan", "tanh", "arcsin", "arccos", "arctan", "arsinh", "arcosh", "artanh", "sinh", "cosh",
    ]
    .map(|name| ctx.registry().function(name));
    while let Some(part) = stack.pop() {
        if !seen.insert(part) {
            continue;
        }
        if seen.len() > 96 {
            return Ok(vec![]);
        }
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(part)?
        else {
            continue;
        };
        if [B::Add.id(), B::Multiply.id(), B::Power.id()].contains(&function) {
            stack.extend(arguments.iter().rev().copied());
        } else if [B::Log.id(), B::Exp.id(), B::Sin.id(), B::Cos.id()].contains(&function)
            || waves.contains(&Some(function))
        {
            if dep.mentions(ctx, part)? {
                result.push(part);
            }
            stack.extend(arguments.iter().rev().copied());
        }
    }
    result.truncate(6);
    Ok(result)
}

pub(crate) fn integrate(i: &Integrator<'_, '_>, f: Expr) -> Result<Option<Expr>, Error> {
    // A quotient/product or a composed power can present a Jacobian
    // factor. Leave lone function calls to the function/tower integrators.
    if !matches!(i.ctx.view(f)?, NodeView::Call { function, .. }
        if function == B::Multiply.id() || function == B::Power.id())
    {
        return Ok(None);
    }
    for u in candidates(i, f)? {
        match attempt(i, f, u) {
            Ok(None) => {}
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => {}
            other => return other,
        }
    }
    Ok(None)
}

fn attempt(i: &Integrator<'_, '_>, f: Expr, u: Expr) -> Result<Option<Expr>, Error> {
    let ctx = i.ctx;
    let b = i.builder(vec![])?;
    let Value::Expr(du) = ctx.call_named(
        "derivative",
        &[
            Value::Expr(u),
            Value::Expr(i.variable),
            Value::Integer(Integer::ONE),
        ],
    )?
    else {
        return Ok(None);
    };
    let du = ctx.force(du)?;
    let (du, inherited) = unguard(ctx, du)?;
    if du == b.integer(0)? {
        return Ok(None);
    }
    let temporary = b.divide(f, du)?;
    let mut dep = Dependence::new(i.variable);
    let real = i.is_real(u)?;
    let domain = if real {
        let Some(reals) = ctx.registry().function("Reals") else {
            return Ok(None);
        };
        Some(ctx.construct(reals, &[])?)
    } else {
        None
    };
    let t = ctx.fresh_symbol(
        u32::MAX - 100 - u32::from(real),
        SymbolOptions {
            domain,
            ..Default::default()
        },
    )?;
    let reduced = substitute_exact(ctx, temporary, &[(u, t)])?;
    let (mut reduced, mut conditions) = unguard(ctx, reduced)?;
    if dep.mentions(ctx, reduced)? {
        let Some(cancel) = ctx.operation("cancel") else {
            return Ok(None);
        };
        let reduced_value = ctx.call(cancel, &[Value::Expr(reduced)])?;
        let Value::Expr(value) = reduced_value else {
            return Ok(None);
        };
        let (body, guards) = unguard(ctx, ctx.force(value)?)?;
        if dep.mentions(ctx, body)? {
            return Ok(None);
        }
        reduced = body;
        conditions.extend(guards);
    }
    let lower = Integrator {
        ctx,
        variable: t,
        method: Method::Algorithms,
        rubi_depth: None,
        citations: Default::default(),
        partial_guards: None,
    };
    let Some(primitive) = lower.solve(reduced, 0)? else {
        return Ok(None);
    };
    if !is_complete(ctx, primitive)? {
        return Ok(None);
    }
    let primitive = ctx.guarded(primitive, &conditions)?;
    let result = ctx.guarded(substitute_exact(ctx, primitive, &[(t, u)])?, &inherited)?;
    let result = i.with_derivative_guards(result)?;
    if i.checked_candidate(f, result)? {
        Ok(Some(result))
    } else {
        Ok(None)
    }
}

fn unguard(ctx: &verin_kernel::Ctx<'_>, expression: Expr) -> Result<(Expr, Vec<Expr>), Error> {
    Ok(match ctx.view(expression)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (expression, Vec::new()),
    })
}
