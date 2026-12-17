//! `root_of`, `all_roots`, and `real_roots` (names proposed).

use cedar_kernel::{Ctx, Error, Expr, Integer, Value};

use crate::certificates::Selection;
use crate::function::root_function;
use crate::order::ordered_roots;
use crate::reading::{expression, lambda_of, polynomial_argument};
use crate::{cache, certificates, invalid, polynomial_error};

/// `root_of(polynomial, variable, index)`: the root at `index` (from 0,
/// root order, counted with multiplicity).
pub(crate) fn root_of_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let polynomial = expression(arguments, 0, "polynomial")?;
    let variable = expression(arguments, 1, "variable")?;
    let index = match arguments.get(2) {
        Some(Value::Integer(value)) => value.clone(),
        _ => return Err(invalid("index", "the index must be an integer")),
    };
    let read = polynomial_argument(ctx, polynomial, variable)?;
    let lambda = lambda_of(ctx, &read)?;
    let root = ctx.construct(root_function(ctx)?, &[lambda, ctx.integer(index.clone())?])?;
    let output = Value::Expr(root);
    if let Some(index) = index.to_i64().and_then(|value| usize::try_from(value).ok()) {
        certificates::record(
            ctx,
            "root_of",
            arguments,
            &output,
            &read,
            Selection::Index(index),
        )?;
    }
    Ok(output)
}

/// `all_roots(polynomial, variable)`: every root, with multiplicity.
pub(crate) fn all_roots_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    roots(ctx, arguments, "all_roots", Selection::All)
}

/// `real_roots(polynomial, variable)`: the real roots, with multiplicity,
/// ascending.
pub(crate) fn real_roots_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    roots(ctx, arguments, "real_roots", Selection::Real)
}

fn roots(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    name: &str,
    selection: Selection,
) -> Result<Value, Error> {
    let real_only = matches!(selection, Selection::Real);
    let polynomial = expression(arguments, 0, "polynomial")?;
    let variable = expression(arguments, 1, "variable")?;
    let read = polynomial_argument(ctx, polynomial, variable)?;
    let factorization = read.factor(ctx.run()).map_err(polynomial_error)?;
    let ordered = ordered_roots(ctx, &factorization.factors)?;
    let function = root_function(ctx)?;
    let mut lambdas: Vec<Option<Expr>> = vec![None; factorization.factors.len()];
    let mut values = Vec::with_capacity(ordered.roots.len());
    for entry in &ordered.roots {
        let factor = &factorization.factors[entry.factor].0;
        if real_only && entry.index >= cache::isolation(ctx, factor)?.real.len() {
            continue;
        }
        let lambda = match lambdas[entry.factor] {
            Some(lambda) => lambda,
            None => {
                let lambda = lambda_of(ctx, factor)?;
                lambdas[entry.factor] = Some(lambda);
                lambda
            }
        };
        let index = ctx.integer(Integer::from_i64(entry.index as i64))?;
        values.push(Value::Expr(ctx.construct(function, &[lambda, index])?));
    }
    let output = Value::List(values);
    certificates::record(ctx, name, arguments, &output, &read, selection)?;
    Ok(output)
}
