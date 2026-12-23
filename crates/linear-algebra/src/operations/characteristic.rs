//! `characteristic_polynomial`: `det(variable·I − matrix)` over the entry
//! domain, with modular reconstruction for dense rational matrices.

use verin_kernel::{Ctx, Error, Expr, Value};

use super::{expression, matrix_argument, not_square, rational_expression, rational_matrix};
use crate::exact;
use crate::matrix::with_guards;
use crate::symbolic::berkowitz::characteristic_coefficients;
use crate::symbolic::{expand, integer, sum};

pub(crate) fn characteristic_polynomial_operation(
    ctx: &Ctx<'_>,
    arguments: &[Value],
) -> Result<Value, Error> {
    let (dense, mut guards) = matrix_argument(ctx, "characteristic_polynomial", arguments, 0)?;
    let variable = expression("characteristic_polynomial", arguments, 1)?;
    if !dense.is_square() {
        return Err(not_square("characteristic_polynomial", &dense));
    }
    let n = dense.rows;
    let rational = rational_matrix(ctx, &dense)?;
    if rational.is_none()
        && let Some(polynomial) =
            crate::domain::compute::characteristic_polynomial(ctx, &dense, variable)?
    {
        guards.extend(verin_core_functions::generator_guards(
            ctx,
            &dense.entries,
            &[polynomial],
        )?);
        return finish(ctx, arguments, variable, polynomial, &guards);
    }
    let (coefficients, numeric) = match rational {
        Some(matrix) => {
            let values = exact::rational::characteristic::coefficients(&matrix, ctx.run())?;
            let mut coefficients = Vec::with_capacity(values.len());
            for value in &values {
                coefficients.push(rational_expression(ctx, value)?);
            }
            (coefficients, true)
        }
        None => (characteristic_coefficients(ctx, n, &dense.entries)?, false),
    };
    let mut terms: Vec<Expr> = Vec::with_capacity(n + 1);
    for (index, &coefficient) in coefficients.iter().enumerate() {
        let power = ctx.power(variable, integer(ctx, (n - index) as i64)?)?;
        terms.push(ctx.multiply(coefficient, power)?);
    }
    let mut polynomial = sum(ctx, &terms)?;
    if !numeric {
        polynomial = expand(ctx, polynomial)?;
    }
    guards.extend(verin_core_functions::generator_guards(
        ctx,
        &dense.entries,
        &[polynomial],
    )?);
    finish(ctx, arguments, variable, polynomial, &guards)
}

pub(crate) fn finish(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    variable: Expr,
    polynomial: Expr,
    guards: &[Expr],
) -> Result<Value, Error> {
    let polynomial = with_guards(ctx, polynomial, guards)?;
    let output = Value::Expr(polynomial);
    let matrix = expression("characteristic_polynomial", arguments, 0)?;
    crate::certificates::record(
        ctx,
        "characteristic_polynomial",
        arguments,
        &output,
        "characteristic_polynomial",
        || Ok(vec![matrix, variable, polynomial]),
    )?;
    Ok(output)
}
