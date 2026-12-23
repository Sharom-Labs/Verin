//! Frobenius and induced matrix norms. Use only the largest Gram
//! eigenvalue for the spectral norm; no singular vectors are needed.

use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, Integer, NodeView, Rational, StaticNotation,
    StaticNotations, Value,
};

use super::{invalid, matrix_argument, rational_matrix};
use crate::matrix::{Dense, split_guards, with_guards};
use crate::symbolic::{integer, is_zero, subtract, sum};

const NAME: &str = "norm";

static ROWS: [StaticNotation; 1] = [StaticNotation::operation(NAME, operation, 0)];
pub(crate) const NOTATIONS: StaticNotations = StaticNotations::new(&ROWS);

fn operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (matrix, mut guards) = matrix_argument(ctx, NAME, arguments, 0)?;
    for &entry in &matrix.entries {
        ctx.check()?;
        if !ctx.facts(entry)?.is_finite_scalar() {
            return Err(invalid("matrix", "matrix norms need finite scalar entries"));
        }
    }
    let value = match arguments.get(1) {
        None | Some(Value::Nothing) => frobenius(ctx, &matrix)?,
        Some(Value::Expr(p)) => {
            let (p, conditions) = split_guards(ctx, ctx.force(*p)?)?;
            guards.extend(conditions);
            match ctx.view(p)? {
                NodeView::Integer(n) if *n == Integer::ONE => axis_norm(ctx, &matrix, false)?,
                NodeView::Integer(n) if n.to_i64() == Some(2) => spectral(ctx, &matrix)?,
                NodeView::Call {
                    function,
                    arguments: [],
                } if function == F::Infinity.id() => axis_norm(ctx, &matrix, true)?,
                _ => {
                    return Err(invalid(
                        "p",
                        "use 1, 2, infinity, or omit p for the Frobenius norm",
                    ));
                }
            }
        }
        _ => {
            return Err(invalid(
                "p",
                "use 1, 2, infinity, or omit p for the Frobenius norm",
            ));
        }
    };
    Ok(Value::Expr(with_guards(ctx, value, &guards)?))
}

fn magnitude(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Magnitude, &[e])
}

fn frobenius(ctx: &Ctx<'_>, matrix: &Dense) -> Result<Expr, Error> {
    let two = integer(ctx, 2)?;
    let mut squares = Vec::with_capacity(matrix.entries.len());
    for &entry in &matrix.entries {
        ctx.check()?;
        let entry = magnitude(ctx, entry)?;
        squares.push(ctx.power(entry, two)?);
    }
    super::spectral::singular::root(ctx, sum(ctx, &squares)?)
}

fn axis_norm(ctx: &Ctx<'_>, matrix: &Dense, rows: bool) -> Result<Expr, Error> {
    if matrix.entries.is_empty() {
        return integer(ctx, 0);
    }
    let (outer, inner) = if rows {
        (matrix.rows, matrix.columns)
    } else {
        (matrix.columns, matrix.rows)
    };
    let mut largest = integer(ctx, 0)?;
    let mut entries = Vec::with_capacity(inner);
    for i in 0..outer {
        ctx.check()?;
        for j in 0..inner {
            let (r, c) = if rows { (i, j) } else { (j, i) };
            entries.push(magnitude(ctx, matrix.entry(r, c))?);
        }
        largest = maximum(ctx, largest, sum(ctx, &entries)?)?;
        entries.clear();
    }
    Ok(largest)
}

/// `max(a, b) = (a + b + |a − b|) / 2` for real values, without splitting
/// on parameter order or assuming that an undecidable comparison is false.
fn maximum(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    fn exact(ctx: &Ctx<'_>, value: Expr) -> Result<Option<Rational>, Error> {
        Ok(match ctx.view(value)? {
            NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
            NodeView::Rational(n) => Some(n.clone()),
            _ => None,
        })
    }
    if a == b || is_zero(ctx, b)? {
        return Ok(a);
    }
    if is_zero(ctx, a)? {
        return Ok(b);
    }
    if let (Some(x), Some(y)) = (exact(ctx, a)?, exact(ctx, b)?) {
        return Ok(if x >= y { a } else { b });
    }
    let delta = magnitude(ctx, subtract(ctx, a, b)?)?;
    let half = ctx.rational(Rational::new(
        Integer::ONE,
        Integer::from_i64(2),
        ctx.run(),
    )?)?;
    ctx.multiply(sum(ctx, &[a, b, delta])?, half)
}

fn spectral(ctx: &Ctx<'_>, matrix: &Dense) -> Result<Expr, Error> {
    // A rectangular diagonal matrix has its absolute diagonal entries as
    // singular values, including when the entries are complex or symbolic.
    let mut diagonal = true;
    for row in 0..matrix.rows {
        for column in 0..matrix.columns {
            if row != column && !is_zero(ctx, matrix.entry(row, column))? {
                diagonal = false;
                break;
            }
        }
        if !diagonal {
            break;
        }
    }
    if diagonal {
        let mut largest = integer(ctx, 0)?;
        for i in 0..matrix.rows.min(matrix.columns) {
            ctx.check()?;
            largest = maximum(ctx, largest, magnitude(ctx, matrix.entry(i, i))?)?;
        }
        return Ok(largest);
    }
    if let Some(a) = rational_matrix(ctx, matrix)? {
        return super::spectral::spectral_norm(ctx, &a);
    }
    // A single row or column has at most one nonzero singular value,
    // so its spectral norm is its Frobenius norm over complex scalars too.
    if matrix.rows == 1 || matrix.columns == 1 {
        return frobenius(ctx, matrix);
    }
    if matrix.rows == 2 || matrix.columns == 2 {
        return two_axis_spectral(ctx, matrix);
    }
    Err(invalid(
        "matrix",
        "p=2 requires rational entries, a diagonal matrix, or at most two rows or columns",
    ))
}

fn two_axis_spectral(ctx: &Ctx<'_>, matrix: &Dense) -> Result<Expr, Error> {
    // Use the smaller Hermitian Gram matrix, M*Mᴴ or Mᴴ*M. The diagonal
    // entries are squared lengths; the off-diagonal entries are conjugates.
    let rows = matrix.rows == 2;
    let length = if rows { matrix.columns } else { matrix.rows };
    let axis = |i, j| {
        if rows {
            matrix.entry(i, j)
        } else {
            matrix.entry(j, i)
        }
    };
    let two = integer(ctx, 2)?;
    let square_magnitude = |e| ctx.power(magnitude(ctx, e)?, two);
    let mut first = Vec::with_capacity(length);
    let mut second = Vec::with_capacity(length);
    let mut cross = Vec::with_capacity(length);
    for i in 0..length {
        ctx.check()?;
        let (a, b) = (axis(0, i), axis(1, i));
        first.push(square_magnitude(a)?);
        second.push(square_magnitude(b)?);
        let Value::Expr(a_conjugate) = ctx.call_named("conjugate", &[Value::Expr(a)])? else {
            return Err(Error::new(
                ErrorKind::Internal,
                "conjugation did not return an expression",
            ));
        };
        cross.push(ctx.multiply(a_conjugate, b)?);
    }
    let a = sum(ctx, &first)?;
    let b = sum(ctx, &second)?;
    let delta = ctx.power(subtract(ctx, a, b)?, two)?;
    let coupling = ctx.multiply(integer(ctx, 4)?, square_magnitude(sum(ctx, &cross)?)?)?;
    let root = |e| super::spectral::singular::root(ctx, e);
    let discriminant = root(ctx.add(delta, coupling)?)?;
    let half = ctx.rational(Rational::new(
        Integer::ONE,
        Integer::from_i64(2),
        ctx.run(),
    )?)?;
    // A sum of squares gives the discriminant, including coincident
    // eigenvalues. The plus root is largest without comparing expressions.
    root(ctx.multiply(half, sum(ctx, &[a, b, discriminant])?)?)
}
