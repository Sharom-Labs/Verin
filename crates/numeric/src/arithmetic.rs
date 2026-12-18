//! Arithmetic on rounded operands. Decode the stored dyadics exactly,
//! compute before rounding, then use the same evaluator as the constructor.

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
pub fn binary(
    ctx: &Ctx<'_>,
    operation: Arithmetic,
    a: Expr,
    b: Expr,
) -> Result<Option<Expr>, Error> {
    apply(ctx, operation, &[a, b])
}

pub(crate) fn hook(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [operation, arguments @ ..] = arguments else {
        return Err(invalid("operation", "missing numeric operation"));
    };
    let args = arguments
        .iter()
        .map(|argument| match argument {
            Value::Expr(e) => Ok(*e),
            _ => Err(invalid("arguments", "expected expression operands")),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let result = match operation {
        Value::Text(name) => match name.as_str() {
            "add" => apply(ctx, Arithmetic::Add, &args),
            "subtract" => apply(ctx, Arithmetic::Subtract, &args),
            "divide" => apply(ctx, Arithmetic::Divide, &args),
            "multiply" => apply(ctx, Arithmetic::Multiply, &args),
            "power" => apply(ctx, Arithmetic::Power, &args),
            _ => Err(invalid("operation", "unrecognized numeric operator")),
        },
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

fn apply(ctx: &Ctx<'_>, op: Arithmetic, operands: &[Expr]) -> Result<Option<Expr>, Error> {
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
    let Some(head) = ctx.registry().function(value::FLOAT) else {
        return Ok(None);
    };
    let mut found = false;
    for &e in operands {
        match ctx.node_kind(e)? {
            verin_kernel::NodeKind::Call(function) if function == head => found = true,
            verin_kernel::NodeKind::Integer | verin_kernel::NodeKind::Rational => {}
            // Mixed symbolic expressions stay symbolic. No implicit rounding
            // of an unknown expression or assumptions about its value.
            _ => return Ok(None),
        }
    }
    if !found {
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
