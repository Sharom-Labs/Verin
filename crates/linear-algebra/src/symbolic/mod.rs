//! Matrices with symbolic entries, computed on expressions. Polynomial
//! normalization comes from the algebra area through `ctx` (`expand` and
//! `cancel`), never by compiling against it.
//!
//! - [`berkowitz`]: the division-free characteristic polynomial, which also
//!   gives the determinant and (by Cayley-Hamilton) the adjugate, so the
//!   determinant and inverse need no division until the last step;
//! - [`elimination`]: Gauss-Jordan over rational functions, for row
//!   reduction, rank, null spaces, and solves of singular or non-square
//!   systems, guarded by its symbolic pivots being nonzero.
//!
//! Only entries outside the entry domain (`crate::domain`) come here.
//! Zero tests rely on `expand`, which reduces every power of `ⅈ` (core
//! construction writes rational powers of -1 canonically); matrices whose
//! entries are polynomials with `ⅈ` use the domain, where `ⅈ² = −1` is exact.

pub(crate) mod berkowitz;
pub(crate) mod elimination;
pub(crate) mod reduction_cases;

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, Integer, NodeView, Value};

use crate::matrix::split_guards;

fn call_one(ctx: &Ctx<'_>, operation: &str, e: Expr) -> Result<Expr, Error> {
    match ctx.call_named(operation, &[Value::Expr(e)])? {
        Value::Expr(result) => Ok(result),
        _ => Err(Error::new(
            ErrorKind::Internal,
            format!("{operation} returned something other than an expression"),
        )),
    }
}

/// `e` multiplied out (polynomials in the entries' symbols).
pub(crate) fn expand(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    call_one(ctx, "expand", e)
}

/// `e` in lowest terms, its value and the guards `cancel` attached.
pub(crate) fn cancel(ctx: &Ctx<'_>, e: Expr) -> Result<(Expr, Vec<Expr>), Error> {
    let reduced = call_one(ctx, "cancel", e)?;
    split_guards(ctx, reduced)
}

pub(crate) fn integer(ctx: &Ctx<'_>, value: i64) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(value))
}

pub(crate) fn is_zero(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(ctx.view(e)?, NodeView::Integer(value) if value.is_zero()))
}

/// Whether `e` is an integer or rational number.
pub(crate) fn is_number(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(
        ctx.view(e)?,
        NodeView::Integer(_) | NodeView::Rational(_)
    ))
}

pub(crate) fn negate(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.multiply(integer(ctx, -1)?, e)
}

pub(crate) fn subtract(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.add(a, negate(ctx, b)?)
}

pub(crate) fn divide(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.multiply(a, ctx.power(b, integer(ctx, -1)?)?)
}

pub(crate) fn sum(ctx: &Ctx<'_>, terms: &[Expr]) -> Result<Expr, Error> {
    match terms {
        [] => integer(ctx, 0),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(BuiltinFunction::Add, terms),
    }
}

/// Whether `e` mentions any symbol (a constant like `1/2 + I/3` does not).
pub(crate) fn has_symbols(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let mut pending = vec![e];
    let mut found = false;
    while let Some(current) = pending.pop() {
        match ctx.view(current)? {
            NodeView::Symbol(_) | NodeView::Pending(_) | NodeView::Slot(_) => found = true,
            NodeView::Call { arguments, .. } => pending.extend_from_slice(arguments),
            NodeView::Apply { head, arguments } => {
                pending.push(head);
                pending.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                pending.push(value);
                pending.extend_from_slice(conditions);
            }
            NodeView::Lambda { body, .. } => pending.push(body),
            _ => {}
        }
    }
    Ok(found)
}

/// Whether `e` contains `target` (a node equal to it, at any depth).
pub(crate) fn mentions(ctx: &Ctx<'_>, e: Expr, target: Expr) -> Result<bool, Error> {
    let mut pending = vec![e];
    while let Some(current) = pending.pop() {
        if current == target {
            return Ok(true);
        }
        match ctx.view(current)? {
            NodeView::Call { arguments, .. } => pending.extend_from_slice(arguments),
            NodeView::Apply { head, arguments } => {
                pending.push(head);
                pending.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                pending.push(value);
                pending.extend_from_slice(conditions);
            }
            NodeView::Lambda { body, .. } => pending.push(body),
            _ => {}
        }
    }
    Ok(false)
}

/// `value ≠ 0`, for a guard on a value that is not identically zero, or
/// `None` when that holds for every value of the symbols. For a fraction in
/// lowest terms only the numerator's factors with symbols are named: the
/// denominator's zeros are already excluded by the guards that produced
/// it, and nonzero numbers never vanish.
pub(crate) fn nonzero_condition(ctx: &Ctx<'_>, value: Expr) -> Result<Option<Expr>, Error> {
    use verin_algebra::zero::{Zero, classify};
    let numerator = verin_algebra::zero::normalize(ctx, numerator(ctx, value)?)?;
    match classify(ctx, numerator)? {
        Zero::No => return Ok(None),
        Zero::Yes => {
            return Err(Error::new(
                ErrorKind::PrecisionNotReached,
                "a proposed elimination divisor is zero",
            ));
        }
        Zero::Symbolic => {}
    }
    let condition =
        ctx.construct_builtin(BuiltinFunction::NotEqual, &[numerator, integer(ctx, 0)?])?;
    Ok(Some(condition))
}

/// The factors of a product that are not negative integer powers.
pub(crate) fn numerator(ctx: &Ctx<'_>, value: Expr) -> Result<Expr, Error> {
    let factors: &[Expr] = match ctx.view(value)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => arguments,
        _ => std::slice::from_ref(&value),
    };
    let mut kept = Vec::with_capacity(factors.len());
    for &factor in factors {
        if !is_reciprocal(ctx, factor)? && !is_number(ctx, factor)? {
            kept.push(factor);
        }
    }
    match kept.as_slice() {
        [] => integer(ctx, 1),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(BuiltinFunction::Multiply, &kept),
    }
}

fn is_reciprocal(ctx: &Ctx<'_>, factor: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: &[_, exponent],
    } = ctx.view(factor)?
    else {
        return Ok(false);
    };
    if function != BuiltinFunction::Power.id() {
        return Ok(false);
    }
    Ok(matches!(ctx.view(exponent)?, NodeView::Integer(value) if value.is_negative()))
}

/// Row `row` of `left` (`n` columns) times column `column` of `right`
/// (`width` columns), expanded.
pub(crate) fn dot(
    ctx: &Ctx<'_>,
    left: &[Expr],
    n: usize,
    row: usize,
    right: &[Expr],
    width: usize,
    column: usize,
) -> Result<Expr, Error> {
    let mut terms = Vec::with_capacity(n);
    for k in 0..n {
        terms.push(ctx.multiply(left[row * n + k], right[k * width + column])?);
    }
    expand(ctx, sum(ctx, &terms)?)
}
