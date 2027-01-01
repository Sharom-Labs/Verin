//! Differential operators in Cartesian and curvilinear Euclidean charts.
//!
//! The scalar differentiator owns differentiability and definedness. In
//! particular a zero obtained by cancellation is still restricted to the
//! domain of the field and of the partial derivatives used to obtain it.

use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, Integer, NodeView, StaticNotation as N,
    StaticNotations, Value,
};

use crate::coordinates;
use crate::derivative::{Definedness, derivative, guard, strip};

mod orthogonal;

static ROWS: [N; 6] = [
    N::operation("coordinate_jacobian", coordinate_jacobian, 0),
    N::operation("curl", |ctx, args| evaluate(ctx, args, Operator::Curl), 0),
    N::operation(
        "divergence",
        |ctx, args| evaluate(ctx, args, Operator::Divergence),
        0,
    ),
    N::operation(
        "gradient",
        |ctx, args| evaluate(ctx, args, Operator::Gradient),
        0,
    ),
    N::operation("hessian", hessian, 0),
    N::operation(
        "laplacian",
        |ctx, args| evaluate(ctx, args, Operator::Laplacian),
        0,
    ),
];
pub(crate) const NOTATIONS: StaticNotations = StaticNotations::new(&ROWS);

#[derive(Clone, Copy)]
enum Operator {
    Curl,
    Divergence,
    Gradient,
    Laplacian,
}

fn variables(ctx: &Ctx<'_>, argument: Option<&Value>) -> Result<Vec<Expr>, Error> {
    let Some(Value::List(list)) = argument else {
        return Err(crate::invalid(
            "variables",
            "give the Cartesian variables explicitly, as a tuple of symbols",
        ));
    };
    if list.is_empty() {
        return Err(crate::invalid(
            "variables",
            "give at least one Cartesian variable",
        ));
    }
    let mut variables = Vec::with_capacity(list.len());
    for item in list {
        let Value::Expr(expr) = item else {
            return Err(crate::invalid(
                "variables",
                "give symbols as Cartesian variables",
            ));
        };
        if !matches!(ctx.view(*expr)?, NodeView::Symbol(_))
            || !ctx.facts(*expr)?.is_finite_scalar()
            || variables.contains(expr)
        {
            return Err(crate::invalid(
                "variables",
                "give distinct finite scalar symbols as Cartesian variables",
            ));
        }
        variables.push(*expr);
    }
    Ok(variables)
}

fn coordinate_jacobian(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(value), ..] = args else {
        return Err(crate::invalid(
            "matrix",
            "give a vector field or a row or column matrix",
        ));
    };
    let chart = selected_chart(ctx, *value, args.get(1))?;
    let axes = match &chart {
        Some(chart) => chart.axes.clone(),
        None => variables(ctx, args.get(1))?,
    };
    let mut domain = Definedness::default();
    let plain = strip_in(ctx, &mut domain, ctx.force_tree(*value)?, chart.as_ref())?;
    let input = if let Some(matrix) = crate::matrices::read(ctx, plain)? {
        if matrix.rows != 1 && matrix.columns != 1 {
            return Err(crate::invalid(
                "matrix",
                "give a vector field or a row or column matrix",
            ));
        }
        matrix.entries
    } else if let Some((source, entries, _)) = coordinates::field_parts(ctx, plain)? {
        if let Some(chart) = &chart
            && chart.expression != source
        {
            let field = coordinates::convert_field(ctx, *value, chart.expression)?;
            let field = strip(ctx, &mut domain, field)?;
            coordinates::field_parts(ctx, field)?
                .expect("conversion returns a chart field")
                .1
                .to_vec()
        } else {
            entries.to_vec()
        }
    } else {
        components(ctx, plain)?
    };
    let input = if let Some(chart) = &chart {
        input
            .iter()
            .map(|&e| coordinates::scalar_in(ctx, e, chart))
            .collect::<Result<Vec<_>, _>>()?
    } else {
        input
    };
    let matrix = crate::matrices::build(
        ctx,
        &crate::matrices::Dense {
            rows: input.len(),
            columns: 1,
            entries: input,
        },
    )?;
    let guards = domain.guards_for(ctx, &[matrix])?;
    let (out, _) = crate::jacobian::jacobian(ctx, guard(ctx, matrix, &guards)?, &axes)?;
    if let Some(chart) = &chart {
        Ok(Value::Expr(guard(ctx, out, &chart.regularity(ctx)?)?))
    } else {
        Ok(Value::Expr(out))
    }
}

fn selected_chart<'w>(
    ctx: &Ctx<'w>,
    expression: Expr,
    argument: Option<&Value>,
) -> Result<Option<coordinates::Chart<'w>>, Error> {
    match argument {
        Some(Value::Expr(chart)) => Ok(Some(coordinates::require(ctx, *chart)?)),
        None | Some(Value::Nothing) => coordinates::infer(ctx, expression)?
            .map(|chart| coordinates::require(ctx, chart))
            .transpose(),
        _ => Ok(None),
    }
}

/// [`strip`], with the conditions written in the coordinates of `chart`: a
/// condition left in another chart's coordinates says nothing about a
/// result that no longer has them.
fn strip_in(
    ctx: &Ctx<'_>,
    domain: &mut Definedness,
    value: Expr,
    chart: Option<&coordinates::Chart<'_>>,
) -> Result<Expr, Error> {
    let (Some(chart), NodeView::Guarded { value, conditions }) = (chart, ctx.view(value)?) else {
        return strip(ctx, domain, value);
    };
    let carrier = ctx.guarded(ctx.integer(Integer::ZERO)?, conditions)?;
    strip(ctx, domain, coordinates::scalar_in(ctx, carrier, chart)?)?;
    Ok(value)
}

fn hessian(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(expression), ..] = args else {
        return Err(crate::invalid("expression", "give a scalar field"));
    };
    let argument = args.get(1);
    let vector_axes = match argument {
        Some(value @ Value::Expr(vector))
            if matches!(ctx.view(*vector)?, NodeView::Symbol(_))
                && ctx
                    .facts(*vector)?
                    .domain
                    .shape
                    .as_ref()
                    .is_some_and(|s| s.0.len() == 1) =>
        {
            Some(crate::jacobian::variables_of(ctx, "hessian", value)?)
        }
        _ => None,
    };
    let chart = if vector_axes.is_some() {
        None
    } else {
        selected_chart(ctx, *expression, argument)?
    };
    let mut domain = Definedness::default();
    let mut field = strip_in(
        ctx,
        &mut domain,
        ctx.force_tree(*expression)?,
        chart.as_ref(),
    )?;
    if let Some(chart) = &chart {
        field = strip(ctx, &mut domain, coordinates::scalar_in(ctx, field, chart)?)?;
    }
    if !ctx.facts(field)?.is_finite_scalar() {
        return Err(crate::invalid(
            "expression",
            "hessian needs a finite scalar field",
        ));
    }
    let chart_guards = chart
        .as_ref()
        .map_or_else(|| Ok(Vec::new()), |chart| chart.regularity(ctx))?;
    let axes = match (&chart, vector_axes) {
        (Some(chart), _) => chart.axes.clone(),
        (None, Some(axes)) => axes,
        (None, None) => variables(ctx, argument)?,
    };
    domain.add_term(ctx, field)?;
    let first = axes
        .iter()
        .map(|&axis| {
            let (partial, _) = derivative(ctx, field, axis, 1)?;
            strip(ctx, &mut domain, partial)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let n = axes.len();
    let mut second = Vec::new();
    for &partial in &first {
        for &axis in &axes {
            ctx.check()?;
            let (entry, _) = derivative(ctx, partial, axis, 1)?;
            let entry = strip(ctx, &mut domain, entry)?;
            domain.add_term(ctx, entry)?;
            second.push(entry);
        }
    }
    // In a regular Euclidean chart the metric correction is symmetric, so
    // symmetry of the coordinate second partials suffices in either basis.
    let symmetric = (0..n).all(|i| (0..i).all(|j| second[i * n + j] == second[j * n + i]));
    let values = if let Some(chart) = &chart
        && chart.kind != coordinates::Kind::Cartesian
    {
        orthogonal::Metric::new(ctx, chart, &mut domain)?.hessian(&first, symmetric)?
    } else if symmetric {
        (0..n)
            .flat_map(|i| second[i * n..i * n + i + 1].iter().copied())
            .collect()
    } else {
        second
    };
    // Put these guards on the whole matrix, not just on a derivative that
    // may be discarded when a caller selects an entry.
    let mut guards = domain.guards_for(ctx, &[])?;
    guards.extend(chart_guards);
    let result = if symmetric {
        crate::matrices::build_symmetric(ctx, n, &values)?
    } else {
        crate::matrices::build(
            ctx,
            &crate::matrices::Dense {
                rows: n,
                columns: n,
                entries: values,
            },
        )?
    };
    Ok(Value::Expr(guard(ctx, result, &guards)?))
}

fn geometric_value(ctx: &Ctx<'_>, name: &str, entries: &[Expr]) -> Result<Expr, Error> {
    let function = ctx.registry().function(name).ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            "the geometric value's head is not registered",
        )
    })?;
    ctx.construct(function, entries)
}

fn components(ctx: &Ctx<'_>, field: Expr) -> Result<Vec<Expr>, Error> {
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(field)?
        && Some(function) == ctx.registry().function("Covector")
    {
        return Ok(arguments.to_vec());
    }
    let read = ctx
        .operation("vector.components")
        .ok_or_else(|| Error::new(ErrorKind::Internal, "vector components are not registered"))?;
    let Value::List(entries) = ctx.call(read, &[Value::Expr(field), Value::Nothing])? else {
        return Err(Error::new(
            ErrorKind::Internal,
            "vector components did not return a list",
        ));
    };
    entries
        .into_iter()
        .map(|entry| match entry {
            Value::Expr(expr) => Ok(expr),
            _ => Err(Error::new(
                ErrorKind::Internal,
                "a vector component is not an expression",
            )),
        })
        .collect()
}

fn evaluate(ctx: &Ctx<'_>, args: &[Value], operator: Operator) -> Result<Value, Error> {
    let Some(Value::Expr(expression)) = args.first() else {
        return Err(crate::invalid(
            "expression",
            "give a scalar or vector field",
        ));
    };
    let argument = args.get(1);
    let chart = selected_chart(ctx, *expression, argument)?;
    let variables = match &chart {
        Some(chart) => chart.axes.clone(),
        None => variables(ctx, argument)?,
    };
    let mut domain = Definedness::default();
    let field = strip_in(
        ctx,
        &mut domain,
        ctx.force_tree(*expression)?,
        chart.as_ref(),
    )?;
    let scalar = ctx.facts(field)?.is_finite_scalar();
    let entries = match (operator, scalar) {
        (Operator::Gradient | Operator::Laplacian, true) => vec![if let Some(chart) = &chart {
            strip(ctx, &mut domain, coordinates::scalar_in(ctx, field, chart)?)?
        } else {
            field
        }],
        (Operator::Gradient, false) => {
            return Err(crate::invalid(
                "expression",
                "gradient needs a finite scalar field",
            ));
        }
        _ => {
            let entries = if let Some((source, values, _)) = coordinates::field_parts(ctx, field)? {
                let Some(chart) = &chart else {
                    return Err(crate::invalid(
                        "variables",
                        "pass a Coordinates system to retain this field's basis",
                    ));
                };
                if chart.expression != source {
                    let field = coordinates::convert_field(ctx, *expression, chart.expression)?;
                    let field = strip(ctx, &mut domain, field)?;
                    coordinates::field_parts(ctx, field)?
                        .expect("conversion returns a chart field")
                        .1
                        .to_vec()
                } else {
                    values.to_vec()
                }
            } else {
                if let Some(chart) = &chart {
                    let world = matches!(ctx.view(chart.frame)?, NodeView::Call { function, .. }
                        if Some(function) == ctx.registry().function("frame_world"));
                    if chart.kind != coordinates::Kind::Cartesian || !world {
                        return Err(crate::invalid(
                            "expression",
                            "construct the field as Vector(X, components) to give it the chart's basis",
                        ));
                    }
                }
                components(ctx, field)?
            };
            let entries = if let Some(chart) = &chart {
                entries
                    .iter()
                    .map(|&e| coordinates::scalar_in(ctx, e, chart))
                    .collect::<Result<Vec<_>, _>>()?
            } else {
                entries
            };
            if entries.len() != variables.len() {
                return Err(Error::new(
                    ErrorKind::ShapeMismatch,
                    "give one Cartesian variable per field component",
                ));
            }
            entries
        }
    };
    if let Some(chart) = &chart
        && chart.kind != coordinates::Kind::Cartesian
    {
        let mut metric = orthogonal::Metric::new(ctx, chart, &mut domain)?;
        let values = metric.evaluate(operator, &entries, scalar)?;
        let result = match operator {
            Operator::Gradient => coordinates::field(ctx, chart.expression, &values, true)?,
            Operator::Curl if values.len() == 3 => {
                coordinates::field(ctx, chart.expression, &values, false)?
            }
            Operator::Laplacian if !scalar => {
                coordinates::field(ctx, chart.expression, &values, false)?
            }
            _ => values[0],
        };
        let mut guards = domain.guards_for(ctx, &values)?;
        guards.extend(chart.regularity(ctx)?);
        return Ok(Value::Expr(guard(ctx, result, &guards)?));
    }
    let mut partial = |row: usize, column: usize, order| -> Result<Expr, Error> {
        ctx.check()?;
        let (result, _) = derivative(ctx, entries[row], variables[column], order)?;
        strip(ctx, &mut domain, result)
    };
    let (values, kind) = match operator {
        Operator::Gradient => (
            (0..variables.len())
                .map(|i| partial(0, i, 1))
                .collect::<Result<Vec<_>, _>>()?,
            Some("Covector"),
        ),
        Operator::Divergence => {
            let terms = (0..variables.len())
                .map(|i| partial(i, i, 1))
                .collect::<Result<Vec<_>, _>>()?;
            (vec![ctx.construct_builtin(F::Add, &terms)?], None)
        }
        Operator::Curl => {
            let minus_one = ctx.integer(Integer::from_i64(-1))?;
            let mut minor = |i, j| {
                ctx.add(
                    partial(j, i, 1)?,
                    ctx.multiply(minus_one, partial(i, j, 1)?)?,
                )
            };
            match variables.len() {
                2 => (vec![minor(0, 1)?], None),
                3 => (
                    vec![minor(1, 2)?, minor(2, 0)?, minor(0, 1)?],
                    Some("Vector"),
                ),
                _ => {
                    return Err(Error::new(
                        ErrorKind::ShapeMismatch,
                        "curl needs a 2D or 3D field",
                    ));
                }
            }
        }
        Operator::Laplacian => (
            (0..entries.len())
                .map(|row| {
                    let terms = (0..variables.len())
                        .map(|column| partial(row, column, 2))
                        .collect::<Result<Vec<_>, _>>()?;
                    ctx.construct_builtin(F::Add, &terms)
                })
                .collect::<Result<Vec<_>, Error>>()?,
            (!scalar).then_some("Vector"),
        ),
    };
    let result = match (kind, &chart) {
        (Some(head), Some(chart)) => {
            coordinates::field(ctx, chart.expression, &values, head == "Covector")?
        }
        (Some(head), None) => geometric_value(ctx, head, &values)?,
        (None, _) => values[0],
    };
    let mut guards = domain.guards_for(ctx, &values)?;
    if let Some(chart) = &chart {
        guards.extend(chart.guards);
    }
    Ok(Value::Expr(guard(ctx, result, &guards)?))
}
