//! Pull fields back to an ordered parameter domain before integrating.

use verin_kernel::{
    BuiltinFunction as B, Construction, Ctx, Error, Expr, NodeView, NotationMetadata, RuleOutcome,
    StandardDomain, StaticNotation as N, StaticNotations, SymbolOptions, Truth, Value,
};
use verin_rewriting::{binder, free_symbols, substitute};

use crate::{coordinates, derivative::derivative, invalid};

const CURVE: &str = verin_integration::CURVE_HEAD;
static ROWS: [N; 5] = [
    N::operation("curve.parametric", parametric, 0),
    N::operation("curve.reversed", reversed, 0),
    N::head(CURVE, 4).with_metadata(curve_metadata),
    N::operation("vector.line_integral", line_integral, 0),
    N::operation(verin_integration::CURVE_PULLBACK, scalar_pullback, 0),
];
pub(crate) const NOTATIONS: StaticNotations = StaticNotations::new(&ROWS);

fn curve_metadata(_: &str) -> NotationMetadata {
    NotationMetadata {
        construct: Some(|c: &mut Construction<'_, '_>| {
            let ctx = c.ctx();
            let [map, a, b, reverse] = *c.arguments() else {
                return Err(invalid("curve", "give a parametric curve"));
            };
            if !matches!(ctx.view(map)?, NodeView::Lambda { arity: 1, .. })
                || !matches!(ctx.view(reverse)?, NodeView::Call { function, arguments: [] }
                    if function == B::True.id() || function == B::False.id())
            {
                return Err(invalid("curve", "give a parametric curve"));
            }
            validate_bounds(ctx, a, b)?;
            Ok(RuleOutcome::Keep)
        }),
        facts: None,
        properties: &[],
    }
}

fn finite_real(ctx: &Ctx<'_>, expression: Expr) -> Result<bool, Error> {
    let facts = ctx.facts(expression)?;
    Ok(facts.is_finite_scalar() && facts.domain.standard.contains(StandardDomain::REALS))
}

fn validate_bounds(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<(), Error> {
    if finite_real(ctx, a)? && finite_real(ctx, b)? {
        let order = ctx.construct_builtin(B::LessOrEqual, &[a, b])?;
        if matches!(ctx.view(order)?, NodeView::Call { function, .. } if function == B::True.id()) {
            return Ok(());
        }
        if let Some(op) = ctx.operation("always")
            && ctx.call(op, &[Value::Expr(order)])? == Value::Truth(Truth::True)
        {
            return Ok(());
        }
    }
    Err(invalid(
        "over",
        "give finite real endpoints in increasing order; reverse the curve with reversed()",
    ))
}

fn curve(ctx: &Ctx<'_>, map: Expr, a: Expr, b: Expr, reverse: bool) -> Result<Expr, Error> {
    let reverse = ctx.construct_builtin(if reverse { B::True } else { B::False }, &[])?;
    ctx.construct(
        ctx.registry().function(CURVE).expect("registered curve"),
        &[map, a, b, reverse],
    )
}

struct Curve {
    guards: Vec<Expr>,
    map: Expr,
    a: Expr,
    b: Expr,
    reverse: bool,
}

fn read_curve(ctx: &Ctx<'_>, value: Expr) -> Result<Curve, Error> {
    let mut guards = Vec::new();
    let value = strip(ctx, value, &mut guards)?;
    let NodeView::Call {
        function,
        arguments: &[map, a, b, sign],
    } = ctx.view(value)?
    else {
        return Err(invalid("along", "give a parametric Curve"));
    };
    if Some(function) != ctx.registry().function(CURVE) {
        return Err(invalid("along", "give a parametric Curve"));
    }
    let reverse =
        matches!(ctx.view(sign)?, NodeView::Call { function, .. } if function == B::True.id());
    Ok(Curve {
        map,
        a,
        b,
        reverse,
        guards,
    })
}

fn reals(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    ctx.construct(
        ctx.registry().function("Reals").expect("registered Reals"),
        &[],
    )
}

fn real_parameter(ctx: &Ctx<'_>, index: u32) -> Result<Expr, Error> {
    ctx.fresh_symbol(
        index,
        SymbolOptions {
            domain: Some(reals(ctx)?),
            ..Default::default()
        },
    )
}

fn tuple_items<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<&'w [Expr], Error> {
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Tuple.id() => Ok(arguments),
        _ => Err(invalid(
            "components",
            "give an ordered tuple of curve components",
        )),
    }
}

fn strip(ctx: &Ctx<'_>, e: Expr, guards: &mut Vec<Expr>) -> Result<Expr, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => {
            guards.extend_from_slice(conditions);
            value
        }
        _ => e,
    })
}

fn instantiate_curve(
    ctx: &Ctx<'_>,
    map: Expr,
    parameter: Expr,
    guards: &mut Vec<Expr>,
) -> Result<Vec<Expr>, Error> {
    let value = strip(ctx, binder::instantiate(ctx, map, &[parameter])?, guards)?;
    let components = tuple_items(ctx, value)?;
    if components.is_empty() {
        return Err(invalid(
            "components",
            "give at least one Cartesian curve component",
        ));
    }
    components
        .iter()
        .map(|&e| {
            let e = strip(ctx, e, guards)?;
            if finite_real(ctx, e)? {
                Ok(e)
            } else {
                Err(invalid(
                    "components",
                    "curve components must be finite real expressions in the real parameter",
                ))
            }
        })
        .collect()
}

fn expressions(values: &[Value], name: &str) -> Result<Vec<Expr>, Error> {
    values
        .iter()
        .map(|v| match v {
            Value::Expr(e) => Ok(*e),
            _ => Err(invalid(name, "give expressions")),
        })
        .collect()
}

fn parametric(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(t), Value::List(parts), Value::List(bounds)] = args else {
        return Err(invalid(
            "over",
            "give a parameter, component tuple and endpoint pair",
        ));
    };
    let NodeView::Symbol(id) = ctx.view(*t)? else {
        return Err(invalid(
            "parameter",
            "give a symbol for the curve parameter",
        ));
    };
    if let Some(domain) = ctx.symbol_definition(id)?.domain
        && domain != reals(ctx)?
    {
        return Err(invalid(
            "parameter",
            "give an undeclared symbol or one declared over Reals",
        ));
    }
    let [a, b] = *expressions(bounds, "over")? else {
        return Err(invalid("over", "give a pair of endpoints"));
    };
    validate_bounds(ctx, a, b)?;
    let body = ctx.construct_builtin(B::Tuple, &expressions(parts, "components")?)?;
    let map = binder::abstract_body(ctx, body, &[*t])?;
    instantiate_curve(ctx, map, real_parameter(ctx, 0)?, &mut Vec::new())?;
    Ok(Value::Expr(curve(ctx, map, a, b, false)?))
}

fn reversed(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(value)] = args else {
        return Err(invalid("curve", "give a parametric Curve"));
    };
    let Curve {
        map,
        a,
        b,
        reverse,
        guards,
    } = read_curve(ctx, ctx.force(*value)?)?;
    Ok(Value::Expr(
        ctx.guarded(curve(ctx, map, a, b, !reverse)?, &guards)?,
    ))
}

fn pullback(
    ctx: &Ctx<'_>,
    field: Expr,
    world_points: Vec<Expr>,
    guards: &mut Vec<Expr>,
) -> Result<(Vec<Expr>, Vec<Expr>), Error> {
    let mut field_guards = Vec::new();
    let field = strip(ctx, field, &mut field_guards)?;
    if let Some((chart, values, false)) = coordinates::field_parts(ctx, field)? {
        let chart = coordinates::require(ctx, chart)?;
        if chart.kind != coordinates::Kind::Cartesian || chart.axes.len() != world_points.len() {
            return Err(invalid(
                "vector",
                "give a Cartesian vector field of the curve's dimension",
            ));
        }
        for &condition in &field_guards {
            if coordinates::infer(ctx, condition)?.is_some_and(|owner| owner != chart.expression) {
                return Err(invalid(
                    "vector",
                    "use one coordinate chart for the vector field",
                ));
            }
        }
        coordinates::infer(ctx, field)?;
        let world = ctx.construct(
            ctx.registry()
                .function("frame_world")
                .expect("registered world frame"),
            &[],
        )?;
        let points = if chart.frame == world {
            world_points
        } else {
            coordinates::change_frame(ctx, &world_points, world, chart.frame, true)?
        };
        let points = points
            .into_iter()
            .map(|p| strip(ctx, p, guards))
            .collect::<Result<Vec<_>, _>>()?;
        let substitutions = chart
            .axes
            .into_iter()
            .zip(points.iter().copied())
            .collect::<Vec<_>>();
        for &condition in field_guards.iter().chain(chart.guards) {
            guards.push(substitute(ctx, condition, &substitutions)?);
        }
        let values = values
            .iter()
            .map(|&e| {
                let e = substitute(ctx, e, &substitutions)?;
                strip(ctx, e, guards)
            })
            .collect::<Result<Vec<_>, _>>()?;
        return Ok((values, points));
    }
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(field)?
        && Some(function) == ctx.registry().function("Vector")
        && arguments.len() == world_points.len()
        && free_symbols(ctx, ctx.guarded(field, &field_guards)?)?.is_empty()
    {
        guards.extend(field_guards);
        let values = arguments
            .iter()
            .map(|&v| strip(ctx, v, guards))
            .collect::<Result<Vec<_>, _>>()?;
        return Ok((values, world_points));
    }
    Err(invalid(
        "vector",
        "give a constant vector or a vector field with an explicit Cartesian chart",
    ))
}

fn line_integral(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(field), Value::Expr(along)] = args else {
        return Err(invalid("along", "give a parametric Curve"));
    };
    let Curve {
        map,
        a,
        b,
        reverse,
        mut guards,
    } = read_curve(ctx, ctx.force(*along)?)?;
    let t = real_parameter(ctx, 0)?;
    let points = instantiate_curve(ctx, map, t, &mut guards)?;
    let (values, points) = pullback(ctx, ctx.force_tree(*field)?, points, &mut guards)?;
    let terms = values
        .into_iter()
        .zip(points)
        .map(|(value, point)| {
            let (velocity, _) = derivative(ctx, point, t, 1)?;
            let velocity = strip(ctx, velocity, &mut guards)?;
            ctx.multiply(value, velocity)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let body = ctx.construct_builtin(B::Add, &terms)?;
    let bounds = if reverse { [b, a] } else { [a, b] };
    Ok(Value::Expr(verin_integration::integrate_on_closed_path(
        ctx, body, t, bounds, &guards,
    )?))
}

// The existing `integrate` operation calls this private lowering hook when
// `over` is a Curve. It returns a guarded scalar integrand in a fresh real
// parameter and ordered bounds, independently of traversal direction.
fn scalar_pullback(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [
        Value::Expr(scalar),
        Value::Expr(variable),
        Value::Expr(over),
    ] = args
    else {
        return Err(invalid("over", "give a parametric Curve"));
    };
    let Curve {
        map,
        a,
        b,
        mut guards,
        ..
    } = read_curve(ctx, *over)?;
    let t = real_parameter(ctx, 0)?;
    let points = instantiate_curve(ctx, map, t, &mut guards)?;
    let axes = match ctx.view(*variable)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Tuple.id() => arguments,
        _ => std::slice::from_ref(variable),
    };
    if axes.len() != points.len() {
        return Err(invalid(
            "variable",
            "give one spatial axis per curve component, in order",
        ));
    }
    let mut ambient = None;
    for (i, &axis) in axes.iter().enumerate() {
        let owner = coordinates::infer(ctx, axis)?;
        if i == 0 {
            ambient = owner;
        } else if owner != ambient {
            return Err(invalid(
                "variable",
                "use one Cartesian chart for all spatial axes",
            ));
        }
    }
    let points_in_chart = match ambient {
        Some(owner) => {
            let chart = coordinates::require(ctx, owner)?;
            if chart.kind != coordinates::Kind::Cartesian || chart.axes != axes {
                return Err(invalid(
                    "variable",
                    "give the Cartesian chart axes in chart order",
                ));
            }
            let world = ctx.construct(
                ctx.registry()
                    .function("frame_world")
                    .expect("registered world frame"),
                &[],
            )?;
            if chart.frame != world {
                coordinates::change_frame(ctx, &points, world, chart.frame, true)?
            } else {
                points.clone()
            }
        }
        None => points.clone(),
    };
    let substitutions = axes
        .iter()
        .copied()
        .zip(points_in_chart)
        .collect::<Vec<_>>();
    let mut domain = crate::derivative::Definedness::default();
    domain.add_term(ctx, *scalar)?;
    for condition in domain.guards_for(ctx, &[])? {
        guards.push(substitute(ctx, condition, &substitutions)?);
    }
    let pulled = strip(ctx, substitute(ctx, *scalar, &substitutions)?, &mut guards)?;
    let two = ctx.integer(verin_kernel::Integer::from_i64(2))?;
    let minus_one = ctx.integer(verin_kernel::Integer::from_i64(-1))?;
    let half = ctx.power(two, minus_one)?;
    // Check the sources before multiplying; a zero speed may otherwise
    // erase a singularity that never appeared as an explicit guard.
    let mut sources = vec![Value::Expr(pulled)];
    let terms = points
        .into_iter()
        .map(|point| {
            let (velocity, _) = derivative(ctx, point, t, 1)?;
            let velocity = strip(ctx, velocity, &mut guards)?;
            sources.extend([Value::Expr(point), Value::Expr(velocity)]);
            ctx.power(velocity, two)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let norm_squared = ctx.construct_builtin(B::Add, &terms)?;
    let speed = ctx.power(norm_squared, half)?;
    let integrand = ctx.guarded(ctx.multiply(pulled, speed)?, &guards)?;
    Ok(Value::List(vec![
        Value::Expr(integrand),
        Value::Expr(t),
        Value::Expr(a),
        Value::Expr(b),
        Value::List(sources),
    ]))
}
