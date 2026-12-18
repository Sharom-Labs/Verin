//! Cheap validation and shape facts for deferred linear algebra.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, FactBits, Facts, NodeView, Shape, Value};

use super::{expression, invalid};
use crate::matrix::{row_entries, split_guards};

fn shape(ctx: &Ctx<'_>, matrix: Expr) -> Result<Option<[Expr; 2]>, Error> {
    let facts = ctx.facts(matrix)?;
    if let Some(Shape(dimensions)) = &facts.domain.shape
        && let [rows, columns] = dimensions.as_slice()
    {
        return Ok(Some([*rows, *columns]));
    }
    // An explicitly deferred expression may not know its shape yet.
    if ctx.pending_operation(matrix)?.is_some() {
        return Ok(None);
    }
    Err(invalid(
        "matrix",
        "pass a matrix, such as Matrix([[1, 2], [3, 4]])",
    ))
}

fn reject_different(ctx: &Ctx<'_>, a: Expr, b: Expr, message: String) -> Result<(), Error> {
    if a != b
        && matches!(ctx.view(a)?, NodeView::Integer(_))
        && matches!(ctx.view(b)?, NodeView::Integer(_))
    {
        return Err(Error::new(ErrorKind::ShapeMismatch, message));
    }
    Ok(())
}

pub(crate) fn facts(ctx: &Ctx<'_>, operation: &str, arguments: &[Value]) -> Result<Facts, Error> {
    let matrix = expression(operation, arguments, 0)?;
    let invertible = operation == "inverse"
        || (operation == "matrix_power"
            && matches!(arguments.get(1), Some(Value::Integer(n)) if n.is_negative()));
    if operation == "matrix_power" && !matches!(arguments.get(1), Some(Value::Integer(_))) {
        return Err(invalid("exponent", "the exponent must be an integer"));
    }
    let Some([rows, columns]) = shape(ctx, matrix)? else {
        return Ok(Facts::default());
    };
    let result = match operation {
        "row_reduce" => Some([rows, columns]),
        "linear_solve" => {
            let Some([right_rows, right_columns]) =
                shape(ctx, expression(operation, arguments, 1)?)?
            else {
                return Ok(Facts::default());
            };
            reject_different(
                ctx,
                rows,
                right_rows,
                "the right side and the matrix must have the same number of rows".into(),
            )?;
            Some([columns, right_columns])
        }
        _ => {
            reject_different(
                ctx,
                rows,
                columns,
                format!("{operation} needs a square matrix"),
            )?;
            if invertible {
                check_tiny_inverse(ctx, matrix)?;
            }
            match operation {
                "determinant" | "characteristic_polynomial" => None,
                _ => Some([rows, columns]),
            }
        }
    };
    let mut facts = Facts::default();
    if let Some(dimensions) = result {
        facts.domain.shape = Some(Shape(dimensions.to_vec()));
    } else {
        facts.bits.0 |= FactBits::SCALAR;
    }
    Ok(facts)
}

/// Establish cheap failures from explicit tiny matrices without computing an
/// inverse (or spending work proportional to the coefficient height).
fn check_tiny_inverse(ctx: &Ctx<'_>, matrix: Expr) -> Result<(), Error> {
    let (value, _) = split_guards(ctx, matrix)?;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(value)?
    else {
        return Ok(());
    };
    if function != crate::matrix::matrix_function(ctx)? {
        return Ok(());
    }
    match arguments {
        [row] => {
            if let Some([entry]) = row_entries(ctx, *row)? {
                let facts = ctx.facts(*entry)?;
                if !facts.bits.contains(FactBits::HAS_PENDING)
                    && facts
                        .bits
                        .contains(FactBits::SCALAR | FactBits::HAS_INFINITY)
                    && !facts.is_finite_scalar()
                {
                    return Err(Error::new(
                        ErrorKind::NotPolynomial,
                        "an inverse entry may be infinite, where field laws fail",
                    ));
                }
                if facts.bits.contains(FactBits::ZERO) {
                    return Err(super::inverse::singular());
                }
            }
        }
        [top, bottom] => {
            if let (Some([a, b]), Some([c, d])) =
                (row_entries(ctx, *top)?, row_entries(ctx, *bottom)?)
            {
                let small = |e| {
                    Ok::<_, Error>(match ctx.view(e)? {
                        NodeView::Integer(n) => n.to_i64().map(i128::from),
                        _ => None,
                    })
                };
                if let (Some(a), Some(b), Some(c), Some(d)) =
                    (small(*a)?, small(*b)?, small(*c)?, small(*d)?)
                    && a * d == b * c
                {
                    return Err(super::inverse::singular());
                }
            }
        }
        _ => {}
    }
    Ok(())
}
