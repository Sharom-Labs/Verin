use verin_arithmetic::{Integer, Rational};
use verin_kernel::{Ctx, Error, Expr, NodeView};

pub const LIMIT: u64 = 10_000;

#[inline]
pub fn number(ctx: &Ctx<'_>, expression: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(expression)? {
        NodeView::Integer(value) => Some(Rational::from_integer(value.clone())),
        NodeView::Rational(value) => Some(value.clone()),
        _ => None,
    })
}

/// For a number node: whether it fits (as [`fits`]) and whether it is 1.
/// `None` for anything else. Clones nothing.
#[inline]
pub fn number_shape(ctx: &Ctx<'_>, expression: Expr) -> Result<Option<(bool, bool)>, Error> {
    Ok(match ctx.view(expression)? {
        NodeView::Integer(value) => Some((value.bit_length() <= LIMIT, *value == Integer::ONE)),
        NodeView::Rational(value) => Some((
            value
                .numerator()
                .bit_length()
                .max(value.denominator().bit_length())
                <= LIMIT,
            false,
        )),
        _ => None,
    })
}

/// The sum of `expressions` when every one is an integer that fits in an
/// `i64` and so does the sum; `None` otherwise.
pub fn small_integer_sum(ctx: &Ctx<'_>, expressions: &[Expr]) -> Result<Option<i64>, Error> {
    let mut sum: i64 = 0;
    for &expression in expressions {
        let NodeView::Integer(value) = ctx.view(expression)? else {
            return Ok(None);
        };
        let Some(next) = value.to_i64().and_then(|value| sum.checked_add(value)) else {
            return Ok(None);
        };
        sum = next;
    }
    Ok(Some(sum))
}

pub fn integer(value: i64) -> Rational {
    Rational::from_integer(Integer::from_i64(value))
}

pub fn leaf(ctx: &Ctx<'_>, value: Rational) -> Result<Expr, Error> {
    if value.is_integer() {
        ctx.integer(value.numerator().clone())
    } else {
        ctx.rational(value)
    }
}

#[inline]
fn size(value: &Rational) -> u64 {
    value
        .numerator()
        .bit_length()
        .max(value.denominator().bit_length())
}

#[inline]
pub fn fits(value: &Rational) -> bool {
    size(value) <= LIMIT
}

/// Base and exponent are both nonzero; the exponent is an integer.
pub fn power(ctx: &Ctx<'_>, base: Rational, exponent: &Rational) -> Result<Option<Expr>, Error> {
    if base == integer(1) {
        return Ok(Some(ctx.integer(Integer::ONE)?));
    }
    if !fits(&base) {
        return Ok(None);
    }
    if base == integer(-1) {
        return Ok(Some(leaf(
            ctx,
            if even(ctx, exponent.numerator())? {
                integer(1)
            } else {
                base
            },
        )?));
    }
    let Some(index) = exponent.numerator().to_i64() else {
        return Ok(None);
    };
    if index.unsigned_abs() > LIMIT / (size(&base) - 1) {
        return Ok(None);
    }
    let value = base
        .power(index, ctx.run())
        .map_err(|error| unexpected(error, "unexpected zero base"))?;
    if fits(&value) {
        Ok(Some(leaf(ctx, value)?))
    } else {
        Ok(None)
    }
}

pub fn even(ctx: &Ctx<'_>, value: &Integer) -> Result<bool, Error> {
    if let Some(small) = value.to_i64() {
        return Ok(small % 2 == 0);
    }
    let (_, remainder) = value.divide_floor(&Integer::from_i64(2), ctx.run())?;
    Ok(remainder.is_zero())
}

/// A division by zero here would be a bug in the caller's checks; interrupts
/// pass through unchanged.
fn unexpected(error: verin_arithmetic::ArithmeticError, what: &str) -> Error {
    match error {
        verin_arithmetic::ArithmeticError::DivisionByZero => {
            Error::new(verin_kernel::ErrorKind::Internal, what)
        }
        other => Error::from(other),
    }
}
