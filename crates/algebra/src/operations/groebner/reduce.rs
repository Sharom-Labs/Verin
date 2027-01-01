//! `reduce(expression, polynomials, variables, order=, modulus=)`.

use verin_core_functions::border::{Answer, Input, keeping};
use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, Value};
use verin_polynomials::PolynomialError;

use super::{Ideal, expressions, modular_polynomial, modulus, order, order_code};
use crate::convert::Builder;
use crate::error::{from_polynomial, invalid_arguments};

const OPERATION: &str = "reduce";

pub(crate) fn reduce_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    keeping(ctx, arguments, reduce)
}

fn reduce(ctx: &Ctx<'_>, input: Input<'_>) -> Result<Answer, Error> {
    let arguments = input.arguments();
    let [
        Value::Expr(expression),
        polynomials,
        variables,
        order_name,
        modulus_value,
    ] = arguments
    else {
        return Err(invalid_arguments(
            OPERATION,
            "an expression, a list of polynomials, a list of variables, an order, and a modulus",
        ));
    };
    let polynomials = expressions(OPERATION, "polynomials", polynomials)?;
    let variables = expressions(OPERATION, "variables", variables)?;
    let order = order(OPERATION, order_name)?;
    let modulus = modulus(OPERATION, modulus_value)?;
    let mut all = vec![*expression];
    all.extend_from_slice(&polynomials);
    let ideal = Ideal::read(ctx, OPERATION, &all, &variables, order)?;
    let mut builder = Builder::new(ctx, &ideal.generators)?;
    let (quotients, remainder) = match modulus {
        Some(modulus) => {
            let integers = ideal
                .polynomials
                .iter()
                .map(|p| modular_polynomial(ctx, p, modulus))
                .collect::<Result<Vec<_>, _>>()?;
            let (quotients, remainder) = integers[0]
                .reduce_modulo(&integers[1..], modulus, ctx.run())
                .map_err(|error| match error {
                    PolynomialError::DivisionByZero => division_by_zero(),
                    other => from_polynomial(other),
                })?;
            let mut built = Vec::with_capacity(quotients.len());
            for quotient in &quotients {
                built.push(ideal.integer_expression(&mut builder, quotient, Some(modulus))?);
            }
            let remainder = ideal.integer_expression(&mut builder, &remainder, Some(modulus))?;
            (built, remainder)
        }
        None => {
            if ideal.polynomials[1..].iter().any(|p| p.is_zero()) {
                return Err(division_by_zero());
            }
            let (quotients, remainder) = ideal.polynomials[0]
                .reduce(&ideal.polynomials[1..], ctx.run())
                .map_err(from_polynomial)?;
            let mut built = Vec::with_capacity(quotients.len());
            for quotient in &quotients {
                built.push(ideal.rational_expression(&mut builder, quotient)?);
            }
            (built, ideal.rational_expression(&mut builder, &remainder)?)
        }
    };
    let answer = input.attach(ctx, remainder)?;
    if ctx.recording()
        && let Value::Expr(output) = *answer.value()
    {
        let tuple = |items: &[Expr]| ctx.claim_call(BuiltinFunction::Tuple, items);
        let code = ctx.integer(Integer::from_i64(order_code(order)))?;
        let modulus = ctx.integer(Integer::from_u64(modulus.map_or(0, |m| m.value())))?;
        let polynomials = tuple(&polynomials)?;
        let variables = tuple(&variables)?;
        let payload = vec![
            *expression,
            polynomials,
            variables,
            code,
            modulus,
            output,
            tuple(&quotients)?,
        ];
        let claim = ctx.claim_call(
            BuiltinFunction::Tuple,
            &[*expression, polynomials, variables, output],
        )?;
        crate::certificates::record_step(
            ctx,
            OPERATION,
            arguments.to_vec(),
            Value::Expr(output),
            claim,
            "polynomial_reduction",
            payload,
        )?;
    }
    Ok(answer)
}

fn division_by_zero() -> Error {
    Error::new(
        verin_kernel::ErrorKind::Undefined { condition: None },
        "reduce by a zero polynomial (modulo the modulus, if given) is undefined",
    )
}
