//! `is_nilpotent`: the condition that some power of the matrix is zero.
//!
//! A square matrix is nilpotent exactly when its characteristic polynomial
//! is `x^n` (Cayley-Hamilton one way; the eigenvalues all zero the other),
//! so the condition is that every coefficient `c_1, ..., c_n` vanishes:
//! `True` when they all are zero, `False` when one is a nonzero number,
//! and otherwise the conjunction of `c_k = 0` over the rest (over `ℚ[x]`,
//! the single equation `g = 0` for their gcd `g`, or `False` when it is
//! constant). Each equation keeps one factor per distinct base, without
//! numbers or exponents: a product vanishes where one of its bases does.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView, Value};

use super::{expression, matrix_argument, not_square, rational_matrix};
use crate::domain::nilpotent::Vanishing;
use crate::exact;
use crate::matrix::with_guards;
use crate::symbolic::berkowitz::characteristic_coefficients;
use crate::symbolic::{expand, integer, is_number, numerator};

pub(crate) fn is_nilpotent_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (dense, mut guards) = matrix_argument(ctx, "is_nilpotent", arguments, 0)?;
    if !dense.is_square() {
        return Err(not_square("is_nilpotent", &dense));
    }
    let n = dense.rows;
    let condition = if let Some(matrix) = rational_matrix(ctx, &dense)? {
        let values = exact::rational::characteristic::coefficients(&matrix, ctx.run())?;
        let nilpotent = values.iter().skip(1).all(|value| value.is_zero());
        truth(ctx, nilpotent)?
    } else {
        match crate::domain::nilpotent::vanishing(ctx, &dense)? {
            Some(Vanishing::Never) => truth(ctx, false)?,
            Some(Vanishing::Where(coefficients)) => vanishing(ctx, &coefficients)?,
            None => {
                let all = characteristic_coefficients(ctx, n, &dense.entries)?;
                let mut expanded = Vec::with_capacity(n);
                for &coefficient in all.iter().skip(1) {
                    expanded.push(expand(ctx, coefficient)?);
                }
                vanishing(ctx, &expanded)?
            }
        }
    };
    super::keep_entry_domains(ctx, &dense, &[condition], &mut guards)?;
    let result = with_guards(ctx, condition, &guards)?;
    let output = Value::Expr(result);
    let matrix = expression("is_nilpotent", arguments, 0)?;
    crate::certificates::record(
        ctx,
        "is_nilpotent",
        arguments,
        &output,
        "is_nilpotent",
        || Ok(vec![matrix, result]),
    )?;
    Ok(output)
}

/// The product's factors without numbers and with positive integer
/// exponents dropped: it vanishes exactly where `value` does (`value` a
/// polynomial).
fn radical(ctx: &Ctx<'_>, value: Expr) -> Result<Expr, Error> {
    let product = numerator(ctx, value)?;
    let factors: Vec<Expr> = match ctx.view(product)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => arguments.to_vec(),
        _ => vec![product],
    };
    let mut bases = Vec::with_capacity(factors.len());
    for factor in factors {
        let base = match ctx.view(factor)? {
            NodeView::Call {
                function,
                arguments: &[base, exponent],
            } if function == BuiltinFunction::Power.id()
                && matches!(ctx.view(exponent)?, NodeView::Integer(value) if value.signum() > 0) =>
            {
                base
            }
            _ => factor,
        };
        if !bases.contains(&base) {
            bases.push(base);
        }
    }
    match bases.as_slice() {
        [only] => Ok(*only),
        _ => ctx.construct_builtin(BuiltinFunction::Multiply, &bases),
    }
}

fn truth(ctx: &Ctx<'_>, value: bool) -> Result<Expr, Error> {
    let constant = if value {
        BuiltinFunction::True
    } else {
        BuiltinFunction::False
    };
    ctx.construct_builtin(constant, &[])
}

/// The condition that every coefficient is zero.
fn vanishing(ctx: &Ctx<'_>, coefficients: &[Expr]) -> Result<Expr, Error> {
    let zero = integer(ctx, 0)?;
    let mut equations = Vec::new();
    for &coefficient in coefficients {
        if coefficient == zero {
            continue;
        }
        // A nonzero number decides it; a constant that is not a number
        // (say `sin(1)² + cos(1)² − 1`) stays a condition.
        if is_number(ctx, coefficient)? {
            return truth(ctx, false);
        }
        let equation =
            ctx.construct_builtin(BuiltinFunction::Equal, &[radical(ctx, coefficient)?, zero])?;
        if !equations.contains(&equation) {
            equations.push(equation);
        }
    }
    match equations.as_slice() {
        [] => truth(ctx, true),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(BuiltinFunction::And, &equations),
    }
}
