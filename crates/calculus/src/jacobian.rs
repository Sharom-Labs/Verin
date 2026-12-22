//! `jacobian(matrix, variables)`: the matrix of first derivatives of a
//! vector's entries with respect to each variable.
//!
//! Work is shared across the whole matrix: variables are taken 64 at a
//! time, each node's dependence on all of them is computed once, and for
//! each variable the rows share one memo of derivatives (the entries of a
//! real Jacobian share most of their subexpressions).

use verin_kernel::{Ctx, Error, ErrorKind, Expr, Integer, NodeView, Value};

use crate::derivative::dependence::VARIABLES_PER_MASK;
use crate::derivative::{Definedness, Differentiator, guard, strip, variable_argument};
use crate::matrices::{self, Dense};

pub(crate) fn jacobian_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(matrix), variables] = arguments else {
        return Err(crate::invalid(
            "matrix",
            "give a Vector and its differentiation variables",
        ));
    };
    let symbols = variables_of(ctx, "jacobian", variables)?;
    let (result, cites) = jacobian(ctx, *matrix, &symbols)?;
    if ctx.recording() {
        crate::certificates::record_jacobian(ctx, arguments, *matrix, &symbols, result, cites)?;
    }
    Ok(Value::Expr(result))
}

pub(crate) fn variables_of(ctx: &Ctx<'_>, op: &str, value: &Value) -> Result<Vec<Expr>, Error> {
    let error = || {
        crate::invalid(
            "variables",
            "give an ordered sequence of scalar variables or a vector symbol of known dimension",
        )
    };
    match value {
        Value::List(variables) => variables
            .iter()
            .map(|variable| match variable {
                Value::Expr(e) if ctx.facts(*e)?.domain.shape.is_none() => {
                    variable_argument(ctx, op, *e, "variables")
                }
                _ => Err(error()),
            })
            .collect(),
        Value::Expr(vector)
            if matches!(ctx.view(*vector)?, NodeView::Symbol(_))
                && ctx
                    .facts(*vector)?
                    .domain
                    .shape
                    .as_ref()
                    .is_some_and(|shape| shape.0.len() == 1) =>
        {
            let Value::List(parts) =
                ctx.call_named("vector.components", &[Value::Expr(*vector), Value::Nothing])?
            else {
                return Err(error());
            };
            parts
                .iter()
                .map(|part| match part {
                    Value::Expr(e) => Ok(*e),
                    _ => Err(error()),
                })
                .collect()
        }
        _ => Err(error()),
    }
}

/// The `m × n` matrix of `∂f_i/∂x_j` for a vector `f` of `m` entries (a
/// column or a row) and `n` variables.
pub(crate) fn jacobian(
    ctx: &Ctx<'_>,
    matrix: Expr,
    variables: &[Expr],
) -> Result<(Expr, Vec<verin_kernel::RuleTheorem>), Error> {
    let mut cites = ctx.recording().then(Vec::new);
    let mut definedness = Definedness::default();
    let value = ctx.force(strip(ctx, &mut definedness, matrix)?)?;
    let functions = if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(value)?
        && Some(function) == ctx.registry().function("Vector")
    {
        std::borrow::Cow::Borrowed(arguments)
    } else if let Some(vector) = matrices::read(ctx, value)? {
        if vector.rows != 1 && vector.columns != 1 {
            return Err(Error::new(
                ErrorKind::ShapeMismatch,
                format!(
                    "jacobian needs a vector, but this matrix is {} × {}",
                    vector.rows, vector.columns
                ),
            ));
        }
        std::borrow::Cow::Owned(vector.entries)
    } else {
        return Err(crate::invalid(
            "matrix",
            "give a Vector or an explicit row or column matrix",
        ));
    };
    let zero = ctx.integer(Integer::ZERO)?;
    let size = functions
        .len()
        .checked_mul(variables.len())
        .ok_or_else(|| crate::invalid("variables", "the Jacobian has too many entries"))?;
    let mut entries = vec![zero; size];
    for (chunk, group) in variables.chunks(VARIABLES_PER_MASK).enumerate() {
        let mut differentiator = Differentiator::new(ctx, group.to_vec())?;
        differentiator.cites = cites;
        differentiator.definedness = std::mem::take(&mut definedness);
        for index in 0..group.len() {
            let column = chunk * VARIABLES_PER_MASK + index;
            for (row, &function) in functions.iter().enumerate() {
                let derivative = differentiator.repeated(function, index, 1)?;
                entries[row * variables.len() + column] = derivative;
            }
        }
        definedness = differentiator.definedness;
        cites = differentiator.cites;
    }
    let dense = Dense {
        rows: functions.len(),
        columns: variables.len(),
        entries,
    };
    let guards = definedness.guards_for(ctx, &dense.entries)?;
    Ok((
        guard(ctx, matrices::build(ctx, &dense)?, &guards)?,
        cites.unwrap_or_default(),
    ))
}
