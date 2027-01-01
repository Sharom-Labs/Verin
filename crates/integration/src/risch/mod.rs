//! Differential towers. Keep the rational base case in the shared
//! integrator; only admit an extension after a structure check. A failed
//! recognition/reduction is *not* evidence of non-elementarity.
mod base;
pub(crate) use base::reduce as reduce_exponential;
mod change;
mod constants;
mod exponentials;
mod general;
pub(crate) use general::integrate_terms;
pub use general::{ExceptionalValues, TowerIntegral, integrate_over_tower};
mod linear_log;
mod negative;
pub(crate) use negative::obstruction;
mod modes;
mod nested;
mod powers;
mod radical;
mod tower;
mod trig;

use crate::{
    build::{self, Builder},
    dependence::Dependence,
    field::{Field, ParameterField as K, ParameterFraction as F},
    operation::Integrator,
    polynomial::{self as p, Polynomial},
    rational, reading,
};
use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, Integer, NodeView, Value};
type P = Polynomial<F>;

fn args(ctx: &Ctx<'_>, e: Expr, head: B) -> Result<Vec<Expr>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == head.id() => arguments.to_vec(),
        _ => vec![e],
    })
}
pub(crate) fn derivative(b: &Builder<'_, '_>, f: Expr) -> Result<Option<Expr>, Error> {
    if b.ctx.operation("derivative").is_none() {
        return Ok(None);
    }
    let Value::Expr(d) = b.ctx.call_named(
        "derivative",
        &[
            Value::Expr(f),
            Value::Expr(b.variable),
            Value::Integer(Integer::ONE),
        ],
    )?
    else {
        return Ok(None);
    };
    Ok(Some(match b.ctx.view(d)? {
        NodeView::Guarded { value, .. } => value,
        _ => d,
    }))
}

/// Recognize a logarithmic derivative before expanding dependent
/// generators such as exp(kx) into powers of exp(x).
fn logarithmic(b: &Builder<'_, '_>, e: Expr) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    let factors = args(ctx, e, B::Multiply)?;
    let minus = b.integer(-1)?;
    for (i, &f) in factors.iter().enumerate() {
        if let NodeView::Call {
            function,
            arguments: &[d, n],
        } = ctx.view(f)?
            && function == B::Power.id()
            && n == minus
            && matches!(ctx.view(d)?, NodeView::Call { .. })
        {
            let mut rest = factors.clone();
            rest.remove(i);
            if let Some(v) = derivative(b, d)?
                && v == b.multiply(&rest)?
            {
                let real = b.real
                    && ctx
                        .facts(d)?
                        .domain
                        .standard
                        .contains(verin_kernel::StandardDomain::REALS);
                return b.logarithm(d, real).map(Some);
            }
        }
    }
    Ok(None)
}

fn collect(
    ctx: &Ctx<'_>,
    dep: &mut Dependence,
    e: Expr,
    heads: &mut Vec<(Expr, Expr, bool)>,
) -> Result<(), Error> {
    if e == dep.variable() || !dep.mentions(ctx, e)? {
        return Ok(());
    }
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    {
        if function == B::Exp.id() || function == B::Log.id() {
            if !heads.iter().any(|h| h.0 == e) {
                heads.push((e, arguments[0], function == B::Exp.id()));
            }
        } else if function == B::Add.id()
            || function == B::Multiply.id()
            || function == B::Power.id()
        {
            for &a in arguments {
                collect(ctx, dep, a, heads)?;
            }
        }
    }
    Ok(())
}
/// Keep arbitrary constants (including algebraic numbers) out of the
/// differential field when they simply scale the integrand. Products of
/// exponential monomials use the sum of the exponents, not independent
/// generators. No analogous splitting is valid for principal logs.
fn solve(b: &Builder<'_, '_>, e: Expr) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
        && function == B::Multiply.id()
    {
        let mut dep = Dependence::new(b.variable);
        let mut constants = vec![];
        let mut exponents = vec![];
        let mut others = vec![];
        for &v in arguments {
            if !dep.mentions(ctx, v)? {
                constants.push(v);
            } else if let NodeView::Call {
                function,
                arguments: &[u],
            } = ctx.view(v)?
                && function == B::Exp.id()
            {
                exponents.push((v, u));
            } else {
                others.push(v)
            }
        }
        if !constants.is_empty() || exponents.len() > 1 {
            if let [(first, a), (second, c)] = exponents.as_slice()
                && others.is_empty()
            {
                // Keep an existing exponential when the other factor is
                // exactly its argument's derivative. Combining exponents
                // first can hide an exact chain rule behind cancellation.
                for (outer, argument, differential) in
                    [(*first, *a, *second), (*second, *c, *first)]
                {
                    if argument != b.variable && derivative(b, argument)? == Some(differential) {
                        constants.push(outer);
                        return b.multiply(&constants).map(Some);
                    }
                }
            }
            if !exponents.is_empty() {
                let arguments: Vec<_> = exponents.iter().map(|&(_, argument)| argument).collect();
                others.push(b.function("exp", b.add(&arguments)?)?);
            }
            let reduced = b.multiply(&others)?;
            let primitive = if !dep.mentions(ctx, reduced)? {
                Some(b.multiply(&[reduced, b.variable])?)
            } else if let Some(ps) = reading::parameters(ctx, &mut dep, reduced)?
                && ps.is_empty()
            {
                change::rational_at(b, b.variable, reduced, b.variable, b.real)?
            } else {
                extension(b, reduced)?
            };
            if let Some(v) = primitive {
                constants.push(v);
                return b.multiply(&constants).map(Some);
            }
        }
    }
    extension(b, e)
}

fn extension(b: &Builder<'_, '_>, e: Expr) -> Result<Option<Expr>, Error> {
    if let Some(answer) = logarithmic(b, e)? {
        return Ok(Some(answer));
    }
    if let Some(v) = modes::affine(b, e)? {
        return Ok(Some(v));
    }
    if let Some(v) = trig::integrate(b, e)? {
        return Ok(Some(v));
    }
    let mut dep = Dependence::new(b.variable);
    let mut heads = vec![];
    collect(b.ctx, &mut dep, e, &mut heads)?;
    if let &[(t, u, exp)] = heads.as_slice() {
        if !exp
            && u == b.variable
            && let Some(v) = modes::logarithm(b, e, t)?
        {
            return Ok(Some(v));
        }
        if let Some(v) = tower::integrate(b, e, t, u, exp)? {
            return Ok(Some(v));
        }
        if !exp && let tower::Decision::Elementary(v) = tower::decide_absolute(b, e, t, u)? {
            return Ok(Some(v));
        }
    } else if let Some(v) = change::dependent(b, e, &heads)? {
        return Ok(Some(v));
    }
    let split_sum = heads.len() > 1
        && matches!(b.ctx.view(e)?,NodeView::Call{function,..} if function==B::Add.id());
    // Dependent affine exponentials have a cheap common coordinate.
    // Do not try to adjoin them independently before that reduction.
    let tried_affine = heads.len() > 1 && !split_sum && heads.iter().all(|h| h.2);
    if tried_affine && let Some(v) = exponentials::integrate(b, e, &heads)? {
        return Ok(Some(v));
    }
    if let tower::Decision::Elementary(v) = nested::decide(b, e, &heads)? {
        return Ok(Some(v));
    }
    // A sum of distinct monomials falls through to linearity. Trying
    // every differential against the *whole* sum would be quadratic.
    if split_sum {
        return Ok(None);
    }
    if let Some(v) = change::pullback(b, e)? {
        return Ok(Some(v));
    }
    if tried_affine {
        Ok(None)
    } else {
        exponentials::integrate(b, e, &heads)
    }
}
pub(crate) fn integrate(i: &Integrator<'_, '_>, e: Expr) -> Result<Option<Expr>, Error> {
    let b = i.builder(vec![])?;
    let solve_power = || {
        if let Some(v) = solve(&b, e)? {
            return Ok(Some(v));
        }
        let normalized = powers::normalize(&b, e)?;
        if let Some(normalized) = normalized {
            if let Some(v) = solve(&b, normalized)? {
                return Ok(Some(v));
            }
            if let Some(v) = change::exponential_differential(&b, normalized)? {
                return Ok(Some(v));
            }
        }
        match constants::exponential(&b, normalized.unwrap_or(e))? {
            tower::Decision::Elementary(v) => Ok(Some(v)),
            tower::Decision::NonElementary(_) => Ok(None),
            tower::Decision::Unsupported => match linear_log::integrate(i, &b, e)? {
                Some(value) => Ok(Some(value)),
                None => radical::integrate(&b, e),
            },
        }
    };
    match solve_power() {
        Ok(Some(answer)) => i.with_derivative_guards(answer).map(Some),
        Err(error) if crate::field::is_not_a_field(&error) => Ok(None),
        other => other,
    }
}

/// Replay the exact decision on a held integral, not an annotation supplied
/// by the caller. This also works after loading the expression from a cache.
pub(crate) fn attempts(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let empty = || Ok(Value::List(vec![]));
    let [Value::Expr(part)] = arguments else {
        return empty();
    };
    let NodeView::Call {
        function,
        arguments: [e, x],
    } = ctx.view(*part)?
    else {
        return empty();
    };
    if Some(function) != ctx.registry().function(crate::INTEGRAL)
        || !matches!(ctx.view(*x)?, NodeView::Symbol(_))
    {
        return empty();
    }
    let builder = Builder {
        ctx,
        variable: *x,
        parameters: vec![],
        real: false,
    };
    let decide = |e| {
        let mut heads = Vec::new();
        collect(ctx, &mut Dependence::new(*x), e, &mut heads)?;
        match heads.as_slice() {
            &[(t, u, exp)] => {
                let direct = tower::decide(&builder, e, t, u, exp)?;
                if !matches!(direct, tower::Decision::Unsupported) {
                    return Ok(direct);
                }
                if !exp {
                    let absolute = tower::decide_absolute(&builder, e, t, u)?;
                    if !matches!(absolute, tower::Decision::Unsupported) {
                        return Ok(absolute);
                    }
                }
                nested::decide(&builder, e, &heads)
            }
            _ => nested::decide(&builder, e, &heads),
        }
    };
    let decision = (|| {
        let direct = decide(*e)?;
        if !matches!(direct, tower::Decision::Unsupported) {
            return Ok(direct);
        }
        let normalized = powers::normalize(&builder, *e)?;
        if let Some(normalized) = normalized {
            let normalized_decision = decide(normalized)?;
            if !matches!(normalized_decision, tower::Decision::Unsupported) {
                return Ok(normalized_decision);
            }
        }
        let decision = constants::exponential(&builder, normalized.unwrap_or(*e))?;
        if !matches!(decision, tower::Decision::Unsupported) {
            return Ok(decision);
        }
        general::decide(&builder, *e)
    })();
    match decision {
        Ok(tower::Decision::NonElementary(reason)) => Ok(Value::List(vec![Value::List(vec![
            Value::Text("risch".into()),
            Value::Text("not elementary".into()),
            Value::Text(reason.to_string()),
        ])])),
        Ok(_) => empty(),
        Err(error) if crate::field::is_not_a_field(&error) => empty(),
        Err(error) => Err(error),
    }
}
