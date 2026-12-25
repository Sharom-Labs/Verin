//! Arithmetic on rounded operands. Decode the stored dyadics exactly,
//! compute before rounding, then use the same evaluator as the constructor.

use verin_arithmetic::Dyadic;
use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView, Value};

use crate::{evaluate, invalid, precision, value};

#[doc(hidden)]
#[derive(Clone, Copy)]
pub enum Arithmetic {
    Add,
    Subtract,
    Multiply,
    Divide,
    Power,
}

/// The fixed operator paths call this before decomposing subtraction and
/// division into symbolic operations. Rounding those intermediate operations
/// would not in general give the correctly rounded difference or quotient.
#[doc(hidden)]
#[inline]
pub fn binary(
    ctx: &Ctx<'_>,
    operation: Arithmetic,
    a: Expr,
    b: Expr,
) -> Result<Option<Expr>, Error> {
    use verin_kernel::NodeKind::{Call, Integer, Rational};
    // An unrounded scalar or a symbolic operand never needs dyadic decoding.
    let left = ctx.node_kind(a)?;
    let right = ctx.node_kind(b)?;
    if !matches!(left, Call(_) | Integer | Rational)
        || !matches!(right, Call(_) | Integer | Rational)
        || (!matches!(left, Call(_)) && !matches!(right, Call(_)))
    {
        return Ok(None);
    }
    apply(ctx, operation, &[a, b])
}

pub(crate) fn hook(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [operation, arguments @ ..] = arguments else {
        return Err(invalid("operation", "missing numeric operation"));
    };
    if let (Value::Text(name), [Value::Expr(a), Value::Expr(b)]) = (operation, arguments) {
        let result = apply(ctx, operator(name)?, &[*a, *b])?;
        return Ok(result.map_or(Value::Nothing, Value::Expr));
    }
    let args = arguments
        .iter()
        .map(|argument| match argument {
            Value::Expr(e) => Ok(*e),
            _ => Err(invalid("arguments", "expected expression operands")),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let result = match operation {
        Value::Text(name) => apply(ctx, operator(name)?, &args),
        Value::Expr(head) => match ctx.view(*head)? {
            NodeView::Function(function) => {
                let Some(args) = exact_operands(ctx, &args)? else {
                    return Ok(Value::Nothing);
                };
                round(ctx, ctx.construct(function, &args)?).map(Some)
            }
            _ => Err(invalid(
                "operation",
                "expected a registered numeric function",
            )),
        },
        _ => Err(invalid("operation", "expected a numeric operation")),
    }?;
    Ok(result.map_or(Value::Nothing, Value::Expr))
}

fn operator(name: &str) -> Result<Arithmetic, Error> {
    match name {
        "add" => Ok(Arithmetic::Add),
        "subtract" => Ok(Arithmetic::Subtract),
        "multiply" => Ok(Arithmetic::Multiply),
        "divide" => Ok(Arithmetic::Divide),
        "power" => Ok(Arithmetic::Power),
        _ => Err(invalid("operation", "unrecognized numeric operator")),
    }
}

/// A small exact operand is already on a binary grid. Do not first
/// construct a new rational expression to mix it with a Float.
fn exact_word(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Dyadic>, Error> {
    let (numerator, exponent) = match ctx.view(e)? {
        NodeView::Integer(n) => (n, 0),
        NodeView::Rational(q) => {
            let Some(d) = q
                .denominator()
                .to_i64()
                .map(|d| d as u64)
                .filter(|d| d.is_power_of_two())
            else {
                return Ok(None);
            };
            (q.numerator(), -i64::from(d.trailing_zeros()))
        }
        _ => return Ok(None),
    };
    if numerator.to_i64().is_none() {
        return Ok(None);
    }
    Ok(Some(Dyadic::from_parts(numerator.clone(), exponent)?))
}

fn dyadic_pair(ctx: &Ctx<'_>, op: Arithmetic, a: Expr, b: Expr) -> Result<Option<Expr>, Error> {
    let pair = match (value::read_float(ctx, a)?, value::read_float(ctx, b)?) {
        (Some(a), Some(b)) => (Some(a), Some(b)),
        (Some(a), None) => (Some(a), exact_word(ctx, b)?),
        (None, Some(b)) => (exact_word(ctx, a)?, Some(b)),
        (None, None) => return Ok(None),
    };
    let (Some(a), Some(b)) = pair else {
        return Ok(None);
    };
    if matches!(op, Arithmetic::Divide) && b.is_zero() {
        // Preserve the symbolic operator's undefined diagnostic.
        return Ok(None);
    }
    ctx.check()?;
    let bits = precision::Precision::of(ctx, &Value::Nothing, &Value::Nothing)?.bits;
    let mode = value::rounding(ctx);
    let result = if let Some(short) = crate::short_dyadic::binary(op, &a, &b, bits, mode) {
        short?
    } else {
        match op {
            Arithmetic::Add => a.add_rounded(&b, bits, mode)?,
            Arithmetic::Subtract => a.subtract_rounded(&b, bits, mode)?,
            Arithmetic::Multiply => a.multiply_rounded(&b, bits, mode, ctx.run())?,
            Arithmetic::Divide => a.divide_rounded(&b, bits, mode, ctx.run())?,
            Arithmetic::Power => unreachable!(),
        }
        .0
    };
    value::float(ctx, &result, bits).map(Some)
}

fn apply(ctx: &Ctx<'_>, op: Arithmetic, operands: &[Expr]) -> Result<Option<Expr>, Error> {
    if !ctx.recording()
        && let [a, b] = operands
        && !matches!(op, Arithmetic::Power)
        && let Some(value) = dyadic_pair(ctx, op, *a, *b)?
    {
        return Ok(Some(value));
    }
    let Some(exact) = exact_operands(ctx, operands)? else {
        return Ok(None);
    };
    let expression = match op {
        Arithmetic::Add => ctx.construct_builtin(BuiltinFunction::Add, &exact)?,
        Arithmetic::Multiply => ctx.construct_builtin(BuiltinFunction::Multiply, &exact)?,
        Arithmetic::Power => ctx.construct_builtin(BuiltinFunction::Power, &exact)?,
        Arithmetic::Subtract | Arithmetic::Divide => {
            let [a, b] = exact.as_slice() else {
                return Err(invalid("arguments", "expected two operands"));
            };
            let minus_one = ctx.integer(verin_arithmetic::Integer::from_i64(-1))?;
            match op {
                Arithmetic::Subtract => ctx.add(*a, ctx.multiply(minus_one, *b)?)?,
                Arithmetic::Divide => ctx.multiply(*a, ctx.power(*b, minus_one)?)?,
                _ => unreachable!(),
            }
        }
    };
    round(ctx, expression).map(Some)
}

fn round(ctx: &Ctx<'_>, exact: Expr) -> Result<Expr, Error> {
    let bits = precision::Precision::of(ctx, &Value::Nothing, &Value::Nothing)?.bits;
    evaluate::rounded(ctx, exact, bits)
}

fn exact_operands(ctx: &Ctx<'_>, operands: &[Expr]) -> Result<Option<Vec<Expr>>, Error> {
    let mut head = None;
    for &e in operands {
        match ctx.node_kind(e)? {
            verin_kernel::NodeKind::Call(function) => {
                if head.or_else(|| ctx.registry().function(value::FLOAT)) != Some(function) {
                    return Ok(None);
                }
                head = Some(function);
            }
            verin_kernel::NodeKind::Integer | verin_kernel::NodeKind::Rational => {}
            // Mixed symbolic expressions stay symbolic. No implicit rounding
            // of an unknown expression or assumptions about its value.
            _ => return Ok(None),
        }
    }
    if head.is_none() {
        return Ok(None);
    }
    operands
        .iter()
        .map(|&e| {
            let Some(number) = value::read_float(ctx, e)? else {
                return Ok(e);
            };
            value::check_rational_size(&number)?;
            ctx.rational(number.to_rational())
        })
        .collect::<Result<_, _>>()
        .map(Some)
}
