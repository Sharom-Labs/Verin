//! Extensions to the polynomial potential solver. Candidate generation does
//! not establish conservativity; the final derivative and its domain do.

use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, FactBits, Facts, IdMap, Integer, NodeView,
    Truth, Value,
};

use super::difference;
use crate::derivative::{Definedness, derivative, strip};

/// Admit expressions whose differentiability on the collected domain we
/// can justify. In particular a piecewise or multivalued primitive can
/// have the right local derivative without establishing a global answer.
fn supported(ctx: &Ctx<'_>, roots: &[Expr]) -> Result<bool, Error> {
    let mut pending = roots.to_vec();
    let mut seen = IdMap::default();
    while let Some(value) = pending.pop() {
        ctx.check()?;
        if seen.insert(value, ()).is_some() {
            continue;
        }
        match ctx.view(value)? {
            NodeView::Integer(_) | NodeView::Rational(_) => (),
            NodeView::Symbol(_) if ctx.facts(value)?.is_finite_scalar() => (),
            NodeView::Guarded { value, .. } => pending.push(value),
            NodeView::Call {
                function,
                arguments,
            } if [F::Add, F::Multiply, F::Exp, F::Sin, F::Cos, F::Tan]
                .iter()
                .any(|f| f.id() == function) =>
            {
                pending.extend(arguments)
            }
            NodeView::Call {
                function,
                arguments: &[base, exponent],
            } if function == F::Power.id()
                && matches!(ctx.view(exponent)?, NodeView::Integer(_)) =>
            {
                pending.push(base)
            }
            NodeView::Call {
                function,
                arguments: &[arg],
            } if Some(function) == ctx.registry().function("arctan") && real(ctx, arg)? => {
                pending.push(arg)
            }
            NodeView::Call {
                function,
                arguments: &[arg],
            } if function == F::Log.id() && ctx.facts(arg)?.bits.contains(FactBits::POSITIVE) => {
                pending.push(arg)
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

fn real(ctx: &Ctx<'_>, expr: Expr) -> Result<bool, Error> {
    Ok(ctx.facts(expr)?.domain.standard.0 & verin_kernel::StandardDomain::REALS != 0)
}

fn domain_facts(
    ctx: &Ctx<'_>,
    conditions: &[Expr],
    zero: Expr,
) -> Result<Vec<(Expr, Facts)>, Error> {
    let mut facts = Vec::new();
    for &condition in conditions {
        let NodeView::Call {
            function,
            arguments: &[a, b],
        } = ctx.view(condition)?
        else {
            continue;
        };
        let (x, positive, negative) = if b == zero {
            (a, F::Greater, F::Less)
        } else if a == zero {
            (b, F::Less, F::Greater)
        } else {
            continue;
        };
        if !real(ctx, x)? {
            continue;
        }
        let bits = if function == positive.id() {
            FactBits::POSITIVE | FactBits::NONZERO | FactBits::NONNEGATIVE
        } else if function == negative.id() {
            FactBits::NEGATIVE | FactBits::NONZERO | FactBits::NONPOSITIVE
        } else if function == F::NotEqual.id() {
            FactBits::NONZERO
        } else {
            continue;
        };
        facts.push((
            x,
            Facts {
                bits: FactBits(bits),
                ..Facts::default()
            },
        ));
    }
    Ok(facts)
}

fn covered(ctx: &Ctx<'_>, conditions: &[Expr], requirements: &[Expr]) -> Result<bool, Error> {
    for &condition in requirements {
        if conditions.contains(&condition)
            || verin_rewriting::decide_condition(ctx, condition)? == Truth::True
        {
            continue;
        }
        let Some(always) = ctx.operation("always") else {
            return Ok(false);
        };
        let query = if conditions.is_empty() {
            condition
        } else {
            ctx.construct_builtin(
                F::Implies,
                &[ctx.construct_builtin(F::And, conditions)?, condition],
            )?
        };
        if !matches!(
            ctx.call(always, &[Value::Expr(query)])?,
            Value::Truth(Truth::True)
        ) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// On the real path away from u = 0, log(|u|) = log(u²)/2. The
/// squared argument lets the derivative checker use ordinary rational
/// cancellation instead of reasoning about sign(u)/|u|. Keep the input
/// guards and explicitly track u != 0 even if a later term cancels.
fn square_log_magnitudes(
    ctx: &Ctx<'_>,
    e: Expr,
    requirements: &mut Definedness,
    depth: u8,
) -> Result<Expr, Error> {
    ctx.check()?;
    if depth == 0 {
        return Ok(e);
    }
    let e = strip(ctx, requirements, e)?;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(e);
    };
    if function == F::Log.id()
        && let &[arg] = arguments
        && let NodeView::Call {
            function,
            arguments: &[inner],
        } = ctx.view(arg)?
        && function == F::Magnitude.id()
        && real(ctx, inner)?
    {
        requirements.require_nonzero(ctx, inner)?;
        let two = ctx.integer(Integer::from_i64(2))?;
        let square = ctx.power(inner, two)?;
        let log = ctx.construct_builtin(F::Log, &[square])?;
        let half = ctx.power(two, ctx.integer(Integer::from_i64(-1))?)?;
        return ctx.multiply(half, log);
    }
    if function == F::Add.id() || function == F::Multiply.id() {
        let parts = arguments
            .iter()
            .map(|&part| square_log_magnitudes(ctx, part, requirements, depth - 1))
            .collect::<Result<Vec<_>, _>>()?;
        return ctx.construct(function, &parts);
    }
    Ok(e)
}

fn normalized_zero(
    ctx: &Ctx<'_>,
    e: Expr,
    zero: Expr,
    requirements: &mut Definedness,
) -> Result<bool, Error> {
    let e = strip(ctx, requirements, e)?;
    if e == zero || verin_algebra::compact_zero(ctx, e)? {
        return Ok(true);
    }
    let Some(cancel) = ctx.operation("cancel") else {
        return Ok(false);
    };
    let Value::Expr(reduced) = ctx.call(cancel, &[Value::Expr(e)])? else {
        return Ok(false);
    };
    Ok(strip(ctx, requirements, reduced)? == zero)
}

fn candidate(
    ctx: &Ctx<'_>,
    axes: &[Expr],
    values: &[Expr],
    order: impl Iterator<Item = usize>,
    zero: Expr,
    domain: &[Expr],
) -> Result<Option<Expr>, Error> {
    let Some(integrate) = ctx.operation("integrate") else {
        return Ok(None);
    };
    let mut requirements = Definedness::default();
    let mut result = zero;
    for i in order {
        let (current, _) = derivative(ctx, result, axes[i], 1)?;
        let residual = strip(ctx, &mut requirements, difference(ctx, values[i], current)?)?;
        if residual == zero || verin_algebra::compact_zero(ctx, residual)? {
            continue;
        }
        let args = [
            Value::Expr(residual),
            Value::Expr(axes[i]),
            Value::Text("auto".into()),
            Value::Nothing,
        ];
        let Value::Expr(primitive) = ctx.call(integrate, &args)? else {
            return Ok(None);
        };
        let primitive = if supported(ctx, &[primitive])? {
            primitive
        } else {
            let rebuilt = square_log_magnitudes(ctx, primitive, &mut requirements, 32)?;
            if rebuilt == primitive || !supported(ctx, &[rebuilt])? {
                return Ok(None);
            }
            rebuilt
        };
        requirements.add_term(ctx, primitive)?;
        let primitive = strip(ctx, &mut requirements, primitive)?;
        result = ctx.add(result, primitive)?;
    }
    requirements.add_term(ctx, result)?;
    for (&axis, &component) in axes.iter().zip(values) {
        let (actual, _) = derivative(ctx, result, axis, 1)?;
        requirements.add_term(ctx, actual)?;
        if !normalized_zero(
            ctx,
            difference(ctx, actual, component)?,
            zero,
            &mut requirements,
        )? {
            return Ok(None);
        }
    }
    if !covered(ctx, domain, &requirements.guards_for(ctx, &[])?)? {
        return Ok(None);
    }
    Ok(Some(result))
}

pub(super) fn primitive(
    ctx: &Ctx<'_>,
    axes: &[Expr],
    components: &[Expr],
    mut domain: Definedness,
) -> Result<Option<Expr>, Error> {
    if !supported(ctx, components)? {
        return Ok(None);
    }
    let values = components
        .iter()
        .map(|&v| {
            domain.add_term(ctx, v)?;
            strip(ctx, &mut domain, v)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let domain = domain.guards_for(ctx, &[])?;
    let zero = ctx.integer(Integer::ZERO)?;
    let facts = domain_facts(ctx, &domain, zero)?;
    // A sign condition on an axis can rule out branch splits in rational
    // primitives of the other axes. Try holding that axis fixed first.
    let strict = |&axis| {
        facts.iter().any(|&(e, ref facts)| {
            e == axis && facts.bits.contains(FactBits::POSITIVE | FactBits::NEGATIVE)
        })
    };
    let reverse_first = axes.first().is_some_and(strict) && !axes.last().is_some_and(strict);
    let result = ctx.with_assumed_facts(&facts, |scoped| {
        let attempt = |reverse| {
            let order = 0..axes.len();
            let result = if reverse {
                candidate(scoped, axes, &values, order.rev(), zero, &domain)
            } else {
                candidate(scoped, axes, &values, order, zero, &domain)
            };
            match result {
                Err(Error {
                    kind: ErrorKind::Undefined { .. } | ErrorKind::InvalidArgument { .. },
                    ..
                }) => Ok(None),
                other => other,
            }
        };
        let first = attempt(reverse_first)?;
        if first.is_some() || axes.len() < 2 {
            Ok(first)
        } else {
            attempt(!reverse_first)
        }
    })?;
    result.map(|value| ctx.guarded(value, &domain)).transpose()
}
