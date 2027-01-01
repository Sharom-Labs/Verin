//! Building and reading expressions through `ctx`. The same functions as in
//! `verin-differential-equations`.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Integer, NodeView, Rational, Value};

pub fn integer(ctx: &Ctx<'_>, value: i64) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(value))
}

pub fn rational(ctx: &Ctx<'_>, value: &Rational) -> Result<Expr, Error> {
    if value.is_integer() {
        return ctx.integer(value.numerator().clone());
    }
    ctx.rational(value.clone())
}

/// `numerator / denominator` for a nonzero `denominator`.
pub fn ratio(ctx: &Ctx<'_>, numerator: i64, denominator: i64) -> Result<Expr, Error> {
    let value = Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        ctx.run(),
    )?;
    rational(ctx, &value)
}

pub fn add(ctx: &Ctx<'_>, terms: &[Expr]) -> Result<Expr, Error> {
    match terms {
        [] => integer(ctx, 0),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(F::Add, terms),
    }
}

pub fn multiply(ctx: &Ctx<'_>, factors: &[Expr]) -> Result<Expr, Error> {
    match factors {
        [] => integer(ctx, 1),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(F::Multiply, factors),
    }
}

pub fn negate(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    multiply(ctx, &[integer(ctx, -1)?, e])
}

pub fn subtract(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    add(ctx, &[a, negate(ctx, b)?])
}

pub fn divide(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    let inverse = ctx.power(b, integer(ctx, -1)?)?;
    multiply(ctx, &[a, inverse])
}

/// `base^exponent`, and `base` itself for the exponent one, which
/// construction keeps where it doesn't know that the base is finite.
pub fn power(ctx: &Ctx<'_>, base: Expr, exponent: i64) -> Result<Expr, Error> {
    if exponent == 1 {
        return Ok(base);
    }
    ctx.power(base, integer(ctx, exponent)?)
}

pub fn square_root(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.power(e, ratio(ctx, 1, 2)?)
}

pub fn exponential(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Exp, &[e])
}

pub fn logarithm(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Log, &[e])
}

pub fn nonzero(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::NotEqual, &[e, integer(ctx, 0)?])
}

pub fn truth(ctx: &Ctx<'_>, value: bool) -> Result<Expr, Error> {
    ctx.construct_builtin(if value { F::True } else { F::False }, &[])
}

/// `f(argument)` for a registered function `name`.
pub fn call(ctx: &Ctx<'_>, name: &str, arguments: &[Expr]) -> Result<Expr, Error> {
    let function = ctx
        .registry()
        .function(name)
        .ok_or_else(|| crate::internal(&format!("the function {name} is not registered")))?;
    ctx.construct(function, arguments)
}

/// The arguments of `e` when it is a call of `builtin`.
pub fn arguments_of<'w>(ctx: &Ctx<'w>, e: Expr, builtin: F) -> Result<Option<&'w [Expr]>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == builtin.id() => Some(arguments),
        _ => None,
    })
}

pub fn rational_value(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => Some(Rational::from_integer(value.clone())),
        NodeView::Rational(value) => Some(value.clone()),
        _ => None,
    })
}

pub fn mentions(ctx: &Ctx<'_>, e: Expr, symbol: Expr) -> Result<bool, Error> {
    ctx.has_free_symbol(e, symbol)
}

/// Another area's operation that returns an expression.
pub fn operation(ctx: &Ctx<'_>, name: &str, arguments: &[Value]) -> Result<Expr, Error> {
    match ctx.call_named(name, arguments)? {
        Value::Expr(e) => ctx.force(e),
        _ => Err(crate::internal(&format!(
            "{name} did not return an expression"
        ))),
    }
}
