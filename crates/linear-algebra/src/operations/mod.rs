//! The registered operations and the argument handling they share.

pub(crate) mod arithmetic;
pub(crate) mod characteristic;
pub(crate) mod cofactor;
pub(crate) mod construction;
pub(crate) mod decomposition;
pub(crate) mod determinant;
pub(crate) mod echelon;
pub(crate) mod inverse;
pub(crate) mod nilpotent;
pub(crate) mod norm;
pub(crate) mod parameter_cases;
pub(crate) mod pending;
pub(crate) mod power;
pub(crate) mod reduction;
pub(crate) mod solve;
pub(crate) mod spaces;
pub(crate) mod spectral;

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, Integer, NodeView, Rational, Value,
};

use verin_core_functions::border::{Answer, Input};

use crate::exact::rational::RationalMatrix;
use crate::matrix::{Dense, read_dense, split_guards, with_guards};

pub(crate) fn invalid(parameter: &str, message: impl Into<String>) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}

pub(crate) fn not_square(operation: &str, dense: &Dense) -> Error {
    Error::new(
        ErrorKind::ShapeMismatch,
        format!(
            "{operation} needs a square matrix, but this one is {} × {}",
            dense.rows, dense.columns
        ),
    )
}

/// The expression argument at `index`.
pub(crate) fn expression(
    operation: &str,
    arguments: &[Value],
    index: usize,
) -> Result<Expr, Error> {
    match arguments.get(index) {
        Some(Value::Expr(e)) => Ok(*e),
        _ => Err(invalid(
            "matrix",
            format!("{operation} takes an expression as argument {}", index + 1),
        )),
    }
}

/// The single expression of an answer, for a certificate's payload: with
/// its conditions, so that the checker sees what the caller gets.
pub(crate) fn expression_of(answer: &Answer) -> Result<Expr, Error> {
    match answer.value() {
        Value::Expr(e) => Ok(*e),
        _ => Err(Error::new(
            ErrorKind::Internal,
            "a matrix operation returned no expression",
        )),
    }
}

/// A nonnegative exact integer argument at `index`, as a size or index.
pub(crate) fn size(arguments: &[Value], index: usize, parameter: &str) -> Result<usize, Error> {
    match arguments.get(index) {
        Some(Value::Integer(value)) => value
            .to_i64()
            .and_then(|value| usize::try_from(value).ok())
            .filter(|&value| value <= u32::MAX as usize)
            .ok_or_else(|| {
                invalid(
                    parameter,
                    format!("{parameter} must be a nonnegative integer"),
                )
            }),
        _ => Err(invalid(
            parameter,
            format!("{parameter} must be an integer"),
        )),
    }
}

/// The matrix argument at `index`: its explicit entries and its guards.
pub(crate) fn matrix_argument(
    ctx: &Ctx<'_>,
    operation: &str,
    arguments: &[Value],
    index: usize,
) -> Result<(Dense, Vec<Expr>), Error> {
    let e = expression(operation, arguments, index)?;
    let (value, guards) = split_guards(ctx, ctx.force(e)?)?;
    Ok((read_dense(ctx, operation, value)?, guards))
}

/// The entries of the matrix argument at `index`; its conditions stay in
/// `input`.
pub(crate) fn open_matrix(
    ctx: &Ctx<'_>,
    operation: &str,
    input: &mut Input<'_>,
    index: usize,
) -> Result<Dense, Error> {
    let Some(value) = input.open(ctx, index)? else {
        return Err(invalid(
            "matrix",
            format!("{operation} takes an expression as argument {}", index + 1),
        ));
    };
    read_dense(ctx, operation, value)
}

/// [`open_matrix`] with proved zeros written as zero, as
/// [`elimination_argument`] reads an operand.
pub(crate) fn open_elimination(
    ctx: &Ctx<'_>,
    operation: &str,
    input: &mut Input<'_>,
    index: usize,
) -> Result<Dense, Error> {
    let mut dense = open_matrix(ctx, operation, input, index)?;
    let mut guards = Vec::new();
    normalize_entries(ctx, &mut dense, &mut guards)?;
    input.require(guards);
    Ok(dense)
}

/// Read an elimination operand before choosing a coefficient ring. A
/// formal generator for an already-zero constant is not an indeterminate.
pub(crate) fn elimination_argument(
    ctx: &Ctx<'_>,
    operation: &str,
    arguments: &[Value],
    index: usize,
) -> Result<(Dense, Vec<Expr>), Error> {
    let (mut dense, mut guards) = matrix_argument(ctx, operation, arguments, index)?;
    normalize_entries(ctx, &mut dense, &mut guards)?;
    Ok((dense, guards))
}

pub(crate) fn normalize_entries(
    ctx: &Ctx<'_>,
    dense: &mut Dense,
    guards: &mut Vec<Expr>,
) -> Result<(), Error> {
    for entry in &mut dense.entries {
        let value = verin_algebra::zero::normalize(ctx, *entry)?;
        if value != *entry {
            guards.extend(verin_core_functions::generator_guards(
                ctx,
                &[*entry],
                &[value],
            )?);
            let (bare, extra) = split_guards(ctx, value)?;
            guards.extend(extra);
            *entry = bare;
        }
    }
    Ok(())
}

/// Preserve domains of entries erased by a strict matrix computation.
pub(crate) fn keep_entry_domains(
    ctx: &Ctx<'_>,
    dense: &Dense,
    output: &[Expr],
    guards: &mut Vec<Expr>,
) -> Result<(), Error> {
    guards.extend(verin_core_functions::generator_guards(
        ctx,
        &dense.entries,
        output,
    )?);
    Ok(())
}

/// One part of a structured result, such as `L` of an LU decomposition. It
/// exists where the whole result does: where all `parts` are defined and the
/// result's `guards` hold.
pub(crate) fn part_of(
    ctx: &Ctx<'_>,
    parts: &[Expr],
    part: Expr,
    guards: Vec<Expr>,
) -> Result<Value, Error> {
    let whole = [Value::List(parts.iter().map(|&e| Value::Expr(e)).collect())];
    verin_core_functions::border::keeping(ctx, &whole, |ctx, mut input| {
        input.require(guards);
        input.attach(ctx, part)
    })
    .and_then(|part| without_proved_constants(ctx, part))
}

/// Leaves out conditions `c ≠ 0` on constants that the exact zero test proves
/// nonzero: the factors of a number matrix may divide by `4 - √5`. A constant
/// that it can't decide keeps its condition.
fn without_proved_constants(ctx: &Ctx<'_>, part: Value) -> Result<Value, Error> {
    use verin_algebra::zero::{Zero, classify};
    let Value::Expr(part) = part else {
        return Ok(part);
    };
    let (value, mut conditions) = split_guards(ctx, part)?;
    let mut failed = None;
    conditions.retain(|&condition| {
        let constant = match ctx.view(condition) {
            Ok(NodeView::Call {
                function,
                arguments: &[constant, zero],
            }) if function == BuiltinFunction::NotEqual.id()
                && matches!(ctx.view(zero), Ok(NodeView::Integer(z)) if z.is_zero()) =>
            {
                constant
            }
            _ => return true,
        };
        match classify(ctx, constant) {
            Ok(zero) => zero != Zero::No,
            Err(error) if matches!(error.kind, ErrorKind::PrecisionNotReached) => true,
            Err(error) => {
                failed = Some(error);
                true
            }
        }
    });
    match failed {
        Some(error) => Err(error),
        None => Ok(Value::Expr(with_guards(ctx, value, &conditions)?)),
    }
}

/// The entries as rationals, if every entry is an integer or a rational.
pub(crate) fn rational_matrix(
    ctx: &Ctx<'_>,
    dense: &Dense,
) -> Result<Option<RationalMatrix>, Error> {
    let mut entries = Vec::with_capacity(dense.entries.len());
    for &entry in &dense.entries {
        match ctx.view(entry)? {
            NodeView::Integer(value) => entries.push(Rational::from_integer(value.clone())),
            NodeView::Rational(value) => entries.push(value.clone()),
            _ => return Ok(None),
        }
    }
    Ok(Some(RationalMatrix {
        rows: dense.rows,
        columns: dense.columns,
        entries,
    }))
}

/// A rational as an expression.
pub(crate) fn rational_expression(ctx: &Ctx<'_>, value: &Rational) -> Result<Expr, Error> {
    if value.is_integer() {
        ctx.integer(value.numerator().clone())
    } else {
        ctx.rational(value.clone())
    }
}

/// The explicit matrix of a rational matrix.
pub(crate) fn from_rational(ctx: &Ctx<'_>, matrix: &RationalMatrix) -> Result<Expr, Error> {
    let mut entries = Vec::with_capacity(matrix.entries.len());
    for value in &matrix.entries {
        entries.push(rational_expression(ctx, value)?);
    }
    crate::matrix::build(ctx, matrix.rows, matrix.columns, &entries)
}

pub(crate) fn integer_value(value: usize) -> Value {
    Value::Integer(Integer::from_i64(value as i64))
}
