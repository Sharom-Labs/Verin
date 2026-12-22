//! Coordinate partial derivatives in the standard Euclidean frame.
//!
//! The scalar differentiator owns differentiability and definedness. In
//! particular a zero obtained by cancellation is still restricted to the
//! domain of the field and of the partial derivatives used to obtain it.

use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, Integer, NodeView, RegistrationError,
    RegistryBuilder, StaticNotation as N, StaticNotations, Value,
};

use crate::derivative::{Definedness, derivative, guard, strip};

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    static ROWS: [N; 4] = [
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
        N::operation(
            "laplacian",
            |ctx, args| evaluate(ctx, args, Operator::Laplacian),
            0,
        ),
    ];
    builder.static_notations(StaticNotations::new(&ROWS))
}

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
    let variables = variables(ctx, args.get(1))?;
    let mut domain = Definedness::default();
    let field = strip(ctx, &mut domain, ctx.force_tree(*expression)?)?;
    let scalar = ctx.facts(field)?.is_finite_scalar();
    let entries = match (operator, scalar) {
        (Operator::Gradient | Operator::Laplacian, true) => vec![field],
        (Operator::Gradient, false) => {
            return Err(crate::invalid(
                "expression",
                "gradient needs a finite scalar field",
            ));
        }
        _ => {
            let entries = components(ctx, field)?;
            if entries.len() != variables.len() {
                return Err(Error::new(
                    ErrorKind::ShapeMismatch,
                    "give one Cartesian variable per field component",
                ));
            }
            entries
        }
    };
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
    let result = match kind {
        Some(head) => geometric_value(ctx, head, &values)?,
        None => values[0],
    };
    let guards = domain.guards_for(ctx, &values)?;
    Ok(Value::Expr(guard(ctx, result, &guards)?))
}
