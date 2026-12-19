//! Versioned, inert `Value` data in a diagnostic expression. An opaque
//! host callback or certificate is deliberately not replayed as a default.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, FactBits, NodeView, Truth, Value};

use crate::{Reason, build, read_text, text};

const VERSION: &str = "resume.v1";

fn tuple<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<Option<&'w [Expr]>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Tuple.id() => Some(arguments),
        _ => None,
    })
}

fn pack(ctx: &Ctx<'_>, tag: &str, items: impl IntoIterator<Item = Expr>) -> Result<Expr, Error> {
    let mut fields = vec![text(ctx, tag)?];
    fields.extend(items);
    ctx.construct_builtin(BuiltinFunction::Tuple, &fields)
}

fn tag<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<Option<(String, &'w [Expr])>, Error> {
    let Some([kind, rest @ ..]) = tuple(ctx, e)? else {
        return Ok(None);
    };
    Ok(read_text(ctx, *kind)?.map(|kind| (kind, rest)))
}

pub(crate) fn is_payload(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(tag(ctx, e)?.is_some_and(|(kind, _)| kind == VERSION))
}

pub fn resume_payload(ctx: &Ctx<'_>, values: &[Value]) -> Result<Expr, Error> {
    let items = values
        .iter()
        .map(|v| encode(ctx, v))
        .collect::<Result<Vec<_>, _>>()?;
    pack(ctx, VERSION, items)
}

fn encode(ctx: &Ctx<'_>, value: &Value) -> Result<Expr, Error> {
    match value {
        Value::Expr(e) if !ctx.stored_facts(*e)?.bits.contains(FactBits::HAS_PENDING) => {
            pack(ctx, "expression", [*e])
        }
        Value::Integer(n) => pack(ctx, "integer", [ctx.integer(n.clone())?]),
        Value::Text(s) => pack(ctx, "text", [text(ctx, s)?]),
        Value::Bool(b) => pack(ctx, if *b { "true" } else { "false" }, []),
        Value::Nothing => pack(ctx, "omitted", []),
        Value::Truth(Truth::True) => pack(ctx, "truth.true", []),
        Value::Truth(Truth::False) => pack(ctx, "truth.false", []),
        Value::Truth(Truth::Unknown) => pack(ctx, "truth.unknown", []),
        Value::Truth(Truth::UnknownWith(e)) => {
            pack(ctx, "truth.with", [encode(ctx, &Value::Expr(*e))?])
        }
        Value::List(items) => {
            let items = items
                .iter()
                .map(|v| encode(ctx, v))
                .collect::<Result<Vec<_>, _>>()?;
            pack(ctx, "list", items)
        }
        Value::Expr(_) | Value::Certificate(_) | Value::CostFunction(_) => {
            pack(ctx, "unavailable", [])
        }
    }
}

pub fn read_resume(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Vec<Value>>, Error> {
    let Some((kind, items)) = tag(ctx, e)? else {
        return Ok(None);
    };
    if kind != VERSION {
        return Ok(None);
    }
    decode_list(ctx, items)
}

fn decode_list(ctx: &Ctx<'_>, items: &[Expr]) -> Result<Option<Vec<Value>>, Error> {
    let mut values = Vec::with_capacity(items.len());
    for &item in items {
        let Some(value) = decode(ctx, item)? else {
            return Ok(None);
        };
        values.push(value);
    }
    Ok(Some(values))
}

fn decode(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Value>, Error> {
    let Some((tag, rest)) = tag(ctx, e)? else {
        return Ok(None);
    };
    Ok(match (tag.as_str(), rest) {
        ("expression", [e]) => Some(Value::Expr(*e)),
        ("integer", [e]) => match ctx.view(*e)? {
            NodeView::Integer(n) => Some(Value::Integer(n.clone())),
            _ => None,
        },
        ("text", [e]) => read_text(ctx, *e)?.map(Value::Text),
        ("true", []) => Some(Value::Bool(true)),
        ("false", []) => Some(Value::Bool(false)),
        ("truth.true", []) => Some(Value::Truth(Truth::True)),
        ("truth.false", []) => Some(Value::Truth(Truth::False)),
        ("truth.unknown", []) => Some(Value::Truth(Truth::Unknown)),
        ("truth.with", [e]) => match decode(ctx, *e)? {
            Some(Value::Expr(e)) => Some(Value::Truth(Truth::UnknownWith(e))),
            _ => None,
        },
        ("omitted", []) => Some(Value::Nothing),
        ("list", items) => decode_list(ctx, items)?.map(Value::List),
        _ => None,
    })
}

/// Keep the proved best form for mathematics, and the exact invocation for
/// replay. The old operation-local resource cap never follows the retry.
pub fn simplify(
    ctx: &Ctx<'_>,
    reason: Reason,
    best: Expr,
    arguments: &[Value],
) -> Result<Expr, Error> {
    let defaults = arguments.iter().enumerate().skip(1).all(|(index, arg)| {
        index == 4
            || matches!(arg, Value::Nothing)
            || (index == 3 && matches!(arg, Value::Text(strategy) if strategy == "passes"))
            || (index == 7 && matches!(arg, Value::Bool(false)))
    });
    if defaults {
        return build(ctx, reason, "simplify", &[best]);
    }
    let mut arguments = arguments.to_vec();
    if let Some(budget) = arguments.get_mut(4) {
        *budget = Value::Nothing;
    }
    let payload = resume_payload(ctx, &arguments)?;
    build(ctx, reason, "simplify", &[best, payload])
}
