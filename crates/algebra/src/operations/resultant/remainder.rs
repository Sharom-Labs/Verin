//! `pseudo_remainder(a, b, variable)` and `subresultants(a, b, variable)`.

use cedar_kernel::{Ctx, Error, ErrorKind, Expr, Value};

use super::{Reading, power};
use crate::certificates::record;
use crate::error::{from_polynomial, invalid_arguments};
use crate::operations::with_guards;

/// `a`, `b`, and `variable`.
fn three_expressions(operation: &str, arguments: &[Value]) -> Result<(Expr, Expr, Expr), Error> {
    match arguments {
        [Value::Expr(a), Value::Expr(b), Value::Expr(variable)] => Ok((*a, *b, *variable)),
        _ => Err(invalid_arguments(
            operation,
            "two polynomials and a variable",
        )),
    }
}

/// `prem(a, b)`: for `a = c_a A`, `b = c_b B` and degrees `m >= n`,
/// `lc(b)**(m - n + 1) * a = c_a c_b**(m - n + 1) * (q B + prem(A, B))`.
/// For `m < n` the remainder is `a`.
pub(crate) fn pseudo_remainder_operation(
    ctx: &Ctx<'_>,
    arguments: &[Value],
) -> Result<Value, Error> {
    let (a, b, variable) = three_expressions("pseudo_remainder", arguments)?;
    let reading = Reading::new(ctx, "pseudo_remainder", &[a, b], variable)?;
    let (left_content, left) = &reading.parts[0];
    let (right_content, right) = &reading.parts[1];
    let Some(n) = reading.degree(right) else {
        return Err(Error::new(
            ErrorKind::Undefined { condition: None },
            "pseudo_remainder by zero is undefined: the divisor is identically zero",
        ));
    };
    let mut quotient = None;
    let (scale, remainder) = match reading.degree(left) {
        Some(m) if m >= n => {
            let remainder = if ctx.recording() {
                // While recording, the quotient too: for the certificate,
                // `q = c_a c_b**(m - n) Q`.
                let (q, remainder) = left
                    .pseudo_divide(right, reading.variable(), ctx.run())
                    .map_err(from_polynomial)?;
                let q_scale =
                    left_content.multiply(&power(ctx, right_content, m - n)?, ctx.run())?;
                quotient = Some(reading.expression(ctx, &q_scale, &q)?);
                remainder
            } else {
                left.pseudo_remainder(right, reading.variable(), ctx.run())
                    .map_err(from_polynomial)?
            };
            let scale = left_content.multiply(&power(ctx, right_content, m - n + 1)?, ctx.run())?;
            (scale, remainder)
        }
        _ => (left_content.clone(), left.clone()),
    };
    let result = reading.expression(ctx, &scale, &remainder)?;
    let output = with_guards(ctx, result, &reading.guards)?;
    if ctx.recording() {
        let quotient = match quotient {
            Some(quotient) => quotient,
            None => ctx.integer(cedar_kernel::Integer::ZERO)?,
        };
        let payload = vec![a, b, variable, output, quotient];
        record(
            ctx,
            "pseudo_remainder",
            &[a, b, variable],
            output,
            "pseudo_division",
            payload,
        )?;
    }
    Ok(Value::Expr(output))
}

/// The subresultant sequence `[f, g, S_k, ...]`: for `f = c_f F` and
/// `g = c_g G` of degrees `m >= n`, an element `S_j(F, G)` scales to
/// `S_j(f, g) = c_f**(n - j) c_g**(m - j) S_j(F, G)`.
pub(crate) fn subresultants_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (a, b, variable) = three_expressions("subresultants", arguments)?;
    let reading = Reading::new(ctx, "subresultants", &[a, b], variable)?;
    let (left_content, left) = &reading.parts[0];
    let (right_content, right) = &reading.parts[1];
    let swapped = reading.degree(left) < reading.degree(right);
    let (f_content, g_content) = if swapped {
        (right_content, left_content)
    } else {
        (left_content, right_content)
    };
    let sequence = left
        .subresultants(right, reading.variable(), ctx.run())
        .map_err(from_polynomial)?;
    let degrees: Vec<usize> = sequence
        .iter()
        .map(|p| reading.degree(p).unwrap_or(0))
        .collect();
    let mut items = Vec::with_capacity(sequence.len());
    let mut builder = crate::convert::Builder::new(ctx, reading.generators())?;
    for (index, element) in sequence.iter().enumerate() {
        let scale = match index {
            0 if sequence.len() == 1 => {
                // One nonzero argument: itself.
                if left.is_zero() {
                    right_content
                } else {
                    left_content
                }
                .clone()
            }
            0 => f_content.clone(),
            1 => g_content.clone(),
            _ => {
                let (m, n, j) = (degrees[0], degrees[1], degrees[index - 1] - 1);
                power(ctx, f_content, n - j)?.multiply(&power(ctx, g_content, m - j)?, ctx.run())?
            }
        };
        let expression = if reading.has_numeric_roots() {
            let rational = reading.rational(ctx, &scale, element)?;
            if index >= 1 {
                check_degree(&reading, &rational, degrees[index])?;
            }
            builder.rational(&rational)?
        } else {
            reading.expression_with(&mut builder, &scale, element)?
        };
        items.push(Value::Expr(with_guards(ctx, expression, &reading.guards)?));
    }
    if ctx.recording() {
        let mut payload = vec![a, b, variable];
        let mut elements = Vec::with_capacity(items.len());
        for item in &items {
            if let Value::Expr(e) = item {
                elements.push(*e);
            }
        }
        payload.extend_from_slice(&elements);
        let claim = ctx.construct_builtin(
            cedar_kernel::BuiltinFunction::Tuple,
            &[
                a,
                b,
                variable,
                ctx.construct_builtin(cedar_kernel::BuiltinFunction::Tuple, &elements)?,
            ],
        )?;
        let inputs = vec![Value::Expr(a), Value::Expr(b), Value::Expr(variable)];
        crate::certificates::record_step(
            ctx,
            "subresultants",
            inputs,
            Value::List(items.clone()),
            claim,
            "subresultant_sequence",
            payload,
        )?;
    }
    Ok(Value::List(items))
}

/// With a numeric root (`I`, `√2`), a leading coefficient divisible by its
/// relation (`I**2 + 1`) would make the sequence differ in shape: refused
/// for now.
fn check_degree(
    reading: &Reading,
    rational: &cedar_polynomials::MultivariateRationalPolynomial,
    expected: usize,
) -> Result<(), Error> {
    let degree = rational
        .terms()
        .iter()
        .map(|(monomial, _)| monomial.exponents()[reading.variable()] as usize)
        .max();
    if degree == Some(expected) {
        return Ok(());
    }
    Err(Error::new(
        ErrorKind::InvalidArgument {
            parameter: "expression".into(),
        },
        "subresultants with a numeric root such as I or sqrt(2): a leading coefficient vanishes by its relation (I**2 = -1), which is not supported yet",
    ))
}
