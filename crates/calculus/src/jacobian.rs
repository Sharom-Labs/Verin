//! `jacobian(matrix, variables)`: the matrix of first derivatives of a
//! vector's entries with respect to each variable.
//!
//! Work is shared across the whole matrix: variables are taken 64 at a
//! time, each node's dependence on all of them is computed once, and for
//! each variable the rows share one memo of derivatives (the entries of a
//! real Jacobian share most of their subexpressions).

use verin_kernel::{Ctx, Error, ErrorKind, Expr, Value};

use crate::derivative::dependence::VARIABLES_PER_MASK;
use crate::derivative::{Definedness, Differentiator, guard, strip, variable_argument};
use crate::matrices::{self, Dense};

pub(crate) fn jacobian_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(matrix), Value::List(variables)] = arguments else {
        return Err(crate::invalid(
            "matrix",
            "jacobian takes a column or row vector and a list of variables",
        ));
    };
    let mut symbols = Vec::with_capacity(variables.len());
    for variable in variables {
        let Value::Expr(variable) = variable else {
            return Err(crate::invalid(
                "variables",
                "jacobian takes a list of variables: symbols or calls such as q(t)",
            ));
        };
        symbols.push(variable_argument(ctx, "jacobian", *variable, "variables")?);
    }
    let (result, cites) = jacobian(ctx, *matrix, &symbols)?;
    if ctx.recording() {
        crate::certificates::record_jacobian(ctx, arguments, *matrix, &symbols, result, cites)?;
    }
    Ok(Value::Expr(result))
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
    let Some(vector) = matrices::read(ctx, value)? else {
        return Err(crate::invalid(
            "matrix",
            "jacobian needs an explicit column or row vector, such as Matrix([[f], [g]])",
        ));
    };
    if vector.rows != 1 && vector.columns != 1 {
        return Err(Error::new(
            ErrorKind::ShapeMismatch,
            format!(
                "jacobian needs a column or row vector, but this matrix is {} × {}",
                vector.rows, vector.columns
            ),
        ));
    }
    let functions = vector.entries;
    let mut entries = vec![Option::<Expr>::None; functions.len() * variables.len()];
    for (chunk, group) in variables.chunks(VARIABLES_PER_MASK).enumerate() {
        let mut differentiator = Differentiator::new(ctx, group.to_vec())?;
        differentiator.cites = cites;
        differentiator.definedness = std::mem::take(&mut definedness);
        for index in 0..group.len() {
            let column = chunk * VARIABLES_PER_MASK + index;
            for (row, &function) in functions.iter().enumerate() {
                let derivative = differentiator.repeated(function, index, 1)?;
                entries[row * variables.len() + column] = Some(derivative);
            }
        }
        definedness = differentiator.definedness;
        cites = differentiator.cites;
    }
    let dense = Dense {
        rows: functions.len(),
        columns: variables.len(),
        entries: entries.into_iter().flatten().collect(),
    };
    let guards = definedness.guards_for(ctx, &dense.entries)?;
    Ok((
        guard(ctx, matrices::build(ctx, &dense)?, &guards)?,
        cites.unwrap_or_default(),
    ))
}
