//! `resultant(a, b, variable)` and `discriminant(a, variable)`.

use cedar_kernel::{Ctx, Error, ErrorKind, Expr, Rational, Value};

use super::{Reading, power};
use crate::error::{from_polynomial, invalid_arguments};
use crate::operations::with_guards;

/// `res(a, b)`: for `a = c_a A` of degree `m` and `b = c_b B` of degree
/// `n`, `res(a, b) = c_a**n c_b**m res(A, B)`; zero when either is zero.
pub(crate) fn resultant_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(a), Value::Expr(b), Value::Expr(variable)] = arguments else {
        return Err(invalid_arguments(
            "resultant",
            "two polynomials and a variable",
        ));
    };
    let reading = Reading::new(ctx, "resultant", &[*a, *b], *variable)?;
    let (left_content, left) = &reading.parts[0];
    let (right_content, right) = &reading.parts[1];
    let resultant = left
        .resultant(right, reading.variable(), ctx.run())
        .map_err(from_polynomial)?;
    let scale = match (reading.degree(left), reading.degree(right)) {
        (Some(m), Some(n)) => {
            power(ctx, left_content, n)?.multiply(&power(ctx, right_content, m)?, ctx.run())?
        }
        _ => Rational::ONE,
    };
    finish(ctx, &reading, &scale, &resultant)
}

/// `disc(a)`: for `a = c A` of degree `m >= 1`,
/// `disc(a) = c**(2 m - 2) disc(A)`. Below degree one it is not defined.
pub(crate) fn discriminant_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(a), Value::Expr(variable)] = arguments else {
        return Err(invalid_arguments(
            "discriminant",
            "a polynomial and a variable",
        ));
    };
    let reading = Reading::new(ctx, "discriminant", &[*a], *variable)?;
    let (content, polynomial) = &reading.parts[0];
    let discriminant = polynomial
        .discriminant(reading.variable(), ctx.run())
        .map_err(from_polynomial)?
        .ok_or_else(|| {
            Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "expression".into(),
                },
                "the discriminant needs a polynomial of degree at least 1 in variable",
            )
        })?;
    let m = reading.degree(polynomial).unwrap_or(1);
    let scale = power(ctx, content, 2 * m - 2)?;
    finish(ctx, &reading, &scale, &discriminant)
}

fn finish(
    ctx: &Ctx<'_>,
    reading: &Reading,
    scale: &Rational,
    polynomial: &cedar_polynomials::MultivariateIntegerPolynomial,
) -> Result<Value, Error> {
    let result: Expr = reading.expression(ctx, scale, polynomial)?;
    Ok(Value::Expr(with_guards(ctx, result, &reading.guards)?))
}
