use cedar_arithmetic::{Integer, Rational};
use cedar_kernel::{Ctx, Error, Expr, NodeView};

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

// Only exact real roots of positive rationals can simplify a nonintegral
// principal complex power to a rational. Bound trial powers by twice LIMIT.
fn root(ctx: &Ctx<'_>, value: &Integer, degree: u32) -> Result<Option<Integer>, Error> {
    if *value == Integer::ONE {
        return Ok(Some(Integer::ONE));
    }
    if u64::from(degree) >= value.bit_length() {
        return Ok(None);
    }
    let bits = value.bit_length().div_ceil(u64::from(degree));
    let mut result = Integer::ZERO;
    for _ in 0..bits {
        ctx.check()?;
        result = result.add(&result);
        let trial = result.add(&Integer::ONE);
        if trial.power(degree, ctx.run())? <= *value {
            result = trial;
        }
    }
    Ok((result.power(degree, ctx.run())? == *value).then_some(result))
}

/// Base and exponent are both nonzero.
pub fn power(
    ctx: &Ctx<'_>,
    mut base: Rational,
    exponent: &Rational,
) -> Result<Option<Expr>, Error> {
    if base == integer(1) {
        return Ok(Some(ctx.integer(Integer::ONE)?));
    }
    if !fits(&base) {
        return Ok(None);
    }
    if !exponent.is_integer() {
        if base.numerator().signum() < 0 {
            return Ok(None);
        }
        let Some(degree) = exponent
            .denominator()
            .to_i64()
            .and_then(|value| u32::try_from(value).ok())
        else {
            return Ok(None);
        };
        let Some(top) = root(ctx, base.numerator(), degree)? else {
            return Ok(None);
        };
        let Some(bottom) = root(ctx, base.denominator(), degree)? else {
            return Ok(None);
        };
        base = Rational::new(top, bottom, ctx.run())
            .map_err(|error| unexpected(error, "zero root denominator"))?;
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
fn unexpected(error: cedar_arithmetic::ArithmeticError, what: &str) -> Error {
    match error {
        cedar_arithmetic::ArithmeticError::DivisionByZero => {
            Error::new(cedar_kernel::ErrorKind::Internal, what)
        }
        other => Error::from(other),
    }
}
