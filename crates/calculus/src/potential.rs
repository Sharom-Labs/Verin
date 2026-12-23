//! A conservative-field answer is based on a verified primitive, not merely
//! vanishing curl. The exact polynomial case has no hidden domain holes.

use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, Expr, IdMap, Integer, NodeView, Truth, Value,
};

use super::coordinates::{self, Kind};
use crate::derivative::{Definedness, derivative, strip};

mod general;

enum ResultKind {
    Found(Expr),
    NotConservative,
    Unknown,
}

fn polynomial(ctx: &Ctx<'_>, roots: &[Expr]) -> Result<bool, Error> {
    let mut pending = roots.to_vec();
    let mut seen = IdMap::default();
    while let Some(e) = pending.pop() {
        ctx.check()?;
        if seen.insert(e, ()).is_some() {
            continue;
        }
        match ctx.view(e)? {
            NodeView::Rational(_) | NodeView::Integer(_) | NodeView::Symbol(_) => (),
            NodeView::Call {
                function,
                arguments,
            } if function == F::Add.id() || function == F::Multiply.id() => {
                pending.extend(arguments)
            }
            NodeView::Call {
                function,
                arguments: &[base, exponent],
            } if function == F::Power.id() => {
                if !matches!(ctx.view(exponent)?, NodeView::Integer(n) if !n.is_negative()) {
                    return Ok(false);
                }
                pending.push(base);
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

fn difference(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.add(a, ctx.multiply(ctx.integer(Integer::from_i64(-1))?, b)?)
}

fn coordinate_potential(ctx: &Ctx<'_>, value: Expr) -> Result<ResultKind, Error> {
    let mut domain = Definedness::default();
    let value = strip(ctx, &mut domain, ctx.force_tree(value)?)?;
    let Some((chart, values, false)) = coordinates::field_parts(ctx, value)? else {
        return Ok(ResultKind::Unknown);
    };
    let chart = coordinates::require(ctx, chart)?;
    if chart.kind != Kind::Cartesian {
        // If F_i is in the orthonormal basis and h_i is the chart scale
        // factor, the gradient equation is d_i potential = h_i F_i. The
        // factors are nonzero on the regular chart. Collect the component
        // domains before multiplying so a cancelled factor cannot hide a hole.
        domain.add_conditions(&chart.regularity(ctx)?);
        let weighted = values
            .iter()
            .zip(chart.factors(ctx)?)
            .map(|(&component, factor)| {
                domain.add_term(ctx, component)?;
                ctx.multiply(component, factor)
            })
            .collect::<Result<Vec<_>, _>>()?;
        return Ok(general::primitive(ctx, &chart.axes, &weighted, domain)?
            .map_or(ResultKind::Unknown, ResultKind::Found));
    }
    domain.add_conditions(chart.guards);
    let guards = domain.guards_for(ctx, &[])?;
    if !guards.is_empty() || !polynomial(ctx, values)? {
        let mut domain = Definedness::default();
        domain.add_conditions(&guards);
        return Ok(general::primitive(ctx, &chart.axes, values, domain)?
            .map_or(ResultKind::Unknown, ResultKind::Found));
    }
    let zero = ctx.integer(Integer::ZERO)?;
    // A constant nonzero antisymmetric derivative proves failure on a full Cartesian chart.
    for i in 0..chart.axes.len() {
        for j in i + 1..chart.axes.len() {
            let (a, _) = derivative(ctx, values[i], chart.axes[j], 1)?;
            let (b, _) = derivative(ctx, values[j], chart.axes[i], 1)?;
            let delta = difference(ctx, a, b)?;
            if delta != zero
                && matches!(
                    ctx.view(delta)?,
                    NodeView::Integer(_) | NodeView::Rational(_)
                )
            {
                return Ok(ResultKind::NotConservative);
            }
        }
    }
    let Some(integrate) = ctx.operation("integrate") else {
        return Ok(ResultKind::Unknown);
    };
    let mut result = zero;
    for (axis, &component) in chart.axes.iter().zip(values) {
        let (current, _) = derivative(ctx, result, *axis, 1)?;
        let residual = difference(ctx, component, current)?;
        if residual == zero || verin_algebra::compact_zero(ctx, residual)? {
            continue;
        }
        let args = [
            Value::Expr(residual),
            Value::Expr(*axis),
            Value::Text("power_rule".into()),
            Value::Nothing,
        ];
        let Value::Expr(primitive) = ctx.call(integrate, &args)? else {
            return Ok(ResultKind::Unknown);
        };
        if !polynomial(ctx, &[primitive])? {
            return Ok(ResultKind::Unknown);
        }
        result = ctx.add(result, primitive)?;
    }
    for (axis, &component) in chart.axes.iter().zip(values) {
        let (actual, _) = derivative(ctx, result, *axis, 1)?;
        let delta = difference(ctx, actual, component)?;
        if delta != zero && !verin_algebra::compact_zero(ctx, delta)? {
            return Ok(ResultKind::Unknown);
        }
    }
    Ok(ResultKind::Found(result))
}

pub(crate) fn conservative(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(value)] = args else {
        return Err(crate::invalid("vector", "give a vector field"));
    };
    Ok(Value::Truth(match coordinate_potential(ctx, *value)? {
        ResultKind::Found(_) => Truth::True,
        ResultKind::NotConservative => Truth::False,
        ResultKind::Unknown => Truth::Unknown,
    }))
}

pub(crate) fn potential(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(value)] = args else {
        return Err(crate::invalid("vector", "give a vector field"));
    };
    match coordinate_potential(ctx, *value)? {
        ResultKind::Found(value) => Ok(Value::Expr(
            ctx.add(value, ctx.fresh_symbol(0, Default::default())?)?,
        )),
        ResultKind::NotConservative => {
            Err(crate::invalid("vector", "this field is not conservative"))
        }
        ResultKind::Unknown => Err(crate::invalid(
            "vector",
            "a potential could not be established on this field's domain",
        )),
    }
}
