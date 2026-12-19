//! Internal presentation hook for numeric values, shared by `str` and
//! `describe` without a dependency from structural queries to evaluation.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, NodeView, PropertyValue, Value};

pub const PROPERTY: &str = "numeric_presentation";

pub struct Presentation {
    pub text: Option<String>,
    pub outside_binary64: bool,
    pub precision: i64,
    pub enclosure: Option<Expr>,
}

pub fn read(ctx: &Ctx<'_>, value: Expr) -> Result<Option<Presentation>, Error> {
    let Some(key) = ctx.registry().property_key(PROPERTY) else {
        return Ok(None);
    };
    let NodeView::Call { function, .. } = ctx.view(value)? else {
        return Ok(None);
    };
    let Some(PropertyValue::Native(hook)) = ctx.property(function, key) else {
        return Ok(None);
    };
    let error = || {
        Error::new(
            ErrorKind::Internal,
            "invalid numeric presentation hook result",
        )
    };
    let Value::List(fields) = hook(ctx, &[Value::Expr(value)])? else {
        return Err(error());
    };
    let fields: [Value; 4] = fields.try_into().map_err(|_| error())?;
    let [
        text,
        Value::Bool(outside_binary64),
        Value::Integer(precision),
        enclosure,
    ] = fields
    else {
        return Err(error());
    };
    let text = match text {
        Value::Text(text) => Some(text),
        Value::Nothing => None,
        _ => return Err(error()),
    };
    let enclosure = match enclosure {
        Value::Expr(interval) => Some(interval),
        Value::Nothing => None,
        _ => return Err(error()),
    };
    Ok(Some(Presentation {
        text,
        outside_binary64,
        precision: precision.to_i64().ok_or_else(error)?,
        enclosure,
    }))
}
