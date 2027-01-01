//! Building and reading expressions through `ctx`.

use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, Expr, Integer, NodeView, Rational, StandardDomain, Truth,
    Value,
};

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

pub fn power(ctx: &Ctx<'_>, base: Expr, exponent: i64) -> Result<Expr, Error> {
    ctx.power(base, integer(ctx, exponent)?)
}

pub fn square_root(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.power(e, ratio(ctx, 1, 2)?)
}

/// `ⅈ = (-1)^(1/2)`.
pub fn imaginary_unit(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    square_root(ctx, integer(ctx, -1)?)
}

pub fn exponential(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Exp, &[e])
}

pub fn logarithm(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Log, &[e])
}

pub fn magnitude(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Magnitude, &[e])
}

pub fn equal(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Equal, &[a, b])
}

pub fn nonzero(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::NotEqual, &[e, integer(ctx, 0)?])
}

/// `e ≥ 0`.
pub fn nonnegative(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::GreaterOrEqual, &[e, integer(ctx, 0)?])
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

pub fn is_call(ctx: &Ctx<'_>, e: Expr, name: &str) -> Result<bool, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call { function, .. } => ctx
            .registry()
            .function_descriptor(function)
            .is_some_and(|descriptor| descriptor.name == name),
        _ => false,
    })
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

/// The terms of a sum, or `e` alone.
pub fn terms(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    Ok(match arguments_of(ctx, e, F::Add)? {
        Some(terms) => terms.to_vec(),
        None => vec![e],
    })
}

/// The factors of a product, or `e` alone.
pub fn factors(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    Ok(match arguments_of(ctx, e, F::Multiply)? {
        Some(factors) => factors.to_vec(),
        None => vec![e],
    })
}

pub fn rational_value(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => Some(Rational::from_integer(value.clone())),
        NodeView::Rational(value) => Some(value.clone()),
        _ => None,
    })
}

pub fn is_zero(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(ctx.view(e)?, NodeView::Integer(value) if value.is_zero()))
}

/// Whether the value is real wherever it is defined, by its facts.
pub fn is_real(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(ctx
        .facts(e)?
        .domain
        .standard
        .contains(StandardDomain::REALS))
}

pub fn mentions(ctx: &Ctx<'_>, e: Expr, symbol: Expr) -> Result<bool, Error> {
    ctx.has_free_symbol(e, symbol)
}

/// The value without its guards, which are added to `conditions`.
pub fn unguard(ctx: &Ctx<'_>, e: Expr, conditions: &mut Vec<Expr>) -> Result<Expr, Error> {
    let e = ctx.force(e)?;
    Ok(match ctx.view(e)? {
        NodeView::Guarded {
            value,
            conditions: guards,
        } => {
            for guard in guards {
                add_condition(ctx, conditions, *guard)?;
            }
            value
        }
        _ => e,
    })
}

/// Adds `condition` unless it is known to hold or already there. A
/// conjunction is added part by part.
pub fn add_condition(
    ctx: &Ctx<'_>,
    conditions: &mut Vec<Expr>,
    condition: Expr,
) -> Result<(), Error> {
    if let Some(parts) = arguments_of(ctx, condition, F::And)? {
        for part in parts {
            add_condition(ctx, conditions, *part)?;
        }
        return Ok(());
    }
    // `v = v` is how a rule says that `v` must be defined: it stays.
    let states_definedness =
        matches!(arguments_of(ctx, condition, F::Equal)?, Some([a, b]) if a == b);
    if (states_definedness || decide(ctx, condition)? != Truth::True)
        && !conditions.contains(&condition)
    {
        conditions.push(condition);
    }
    Ok(())
}

/// What the facts of its parts say about `condition`.
pub fn decide(ctx: &Ctx<'_>, condition: Expr) -> Result<Truth, Error> {
    if arguments_of(ctx, condition, F::True)?.is_some() {
        return Ok(Truth::True);
    }
    if arguments_of(ctx, condition, F::False)?.is_some() {
        return Ok(Truth::False);
    }
    verin_rewriting::decide_condition(ctx, condition)
}

/// The conjunction of `conditions`.
pub fn conjunction(ctx: &Ctx<'_>, conditions: &[Expr]) -> Result<Expr, Error> {
    match conditions {
        [] => truth(ctx, true),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(F::And, conditions),
    }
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

/// `∂e/∂variable`, with the conditions under which the rule holds (a point
/// off a branch cut, for example) as guards.
pub fn derivative(ctx: &Ctx<'_>, e: Expr, variable: Expr) -> Result<Expr, Error> {
    operation(
        ctx,
        "derivative",
        &[
            Value::Expr(e),
            Value::Expr(variable),
            Value::Integer(Integer::ONE),
        ],
    )
}

/// `e` in the form `rewrite` (`expand`, `cancel`, `factor`) gives it, or as
/// it is where that does not apply.
pub fn rewritten(ctx: &Ctx<'_>, rewrite: &str, e: Expr) -> Result<Expr, Error> {
    match operation(ctx, rewrite, &[Value::Expr(e)]) {
        Ok(value) => Ok(value),
        Err(error) if crate::is_recoverable(&error) => Ok(e),
        Err(error) => Err(error),
    }
}

/// `e` with the symbols replaced, all at once; `None` where that is
/// undefined everywhere.
pub fn substitute(
    ctx: &Ctx<'_>,
    e: Expr,
    replacements: &[(Expr, Expr)],
) -> Result<Option<Expr>, Error> {
    match verin_rewriting::substitute(ctx, e, replacements) {
        Ok(value) => Ok(Some(value)),
        Err(error) if crate::is_undefined(&error) => Ok(None),
        Err(error) => Err(error),
    }
}

/// Whether `part` is `e`, or one of the terms and factors `e` is built of.
pub fn mentions_part(ctx: &Ctx<'_>, e: Expr, part: Expr) -> Result<bool, Error> {
    if e == part {
        return Ok(true);
    }
    for builtin in [F::Add, F::Multiply] {
        for &inner in arguments_of(ctx, e, builtin)?.unwrap_or(&[]) {
            if mentions_part(ctx, inner, part)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}
