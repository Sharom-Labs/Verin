//! `verin_value`: an owned engine `Value` (an expression handle, a bool, a
//! truth value, an exact integer, text, a list, a certificate, or nothing),
//! for arguments and results the typed signatures don't spell out in C
//! types, and for the generic entry point. Plus the conversions between
//! values and the typed API's Rust types.

use verin::{Certificate, Cost, Ctx, Error, Expr, Integer, NodeView, Truth, Value};

use crate::raw::invalid;

/// `verin_value_kind` numbers (part of the ABI).
pub fn kind(value: &Value) -> i32 {
    match value {
        Value::Expr(_) => 1,
        Value::Bool(_) => 2,
        Value::Truth(_) => 3,
        Value::Integer(_) => 4,
        Value::Text(_) => 5,
        Value::List(_) => 6,
        Value::Certificate(_) => 7,
        Value::Nothing | Value::CostFunction(_) => 8,
    }
}

/// `verin_truth` numbers.
pub fn truth_number(truth: Truth) -> i32 {
    match truth {
        Truth::False => 0,
        Truth::True => 1,
        Truth::Unknown | Truth::UnknownWith(_) => 2,
    }
}

pub fn truth(number: i32, parameter: &str) -> Result<Truth, Error> {
    match number {
        0 => Ok(Truth::False),
        1 => Ok(Truth::True),
        2 => Ok(Truth::Unknown),
        other => Err(invalid(
            parameter,
            format!(
                "`{parameter}` is {other}, not a truth value (VERIN_FALSE, VERIN_TRUE, or VERIN_UNKNOWN)"
            ),
        )),
    }
}

/// An expression handle from C, where 0 (`VERIN_NO_EXPRESSION`) means
/// absent. The all-zero handle is never valid, since no workspace has
/// identifier 0.
pub fn optional_expression(bits: u64) -> Option<Expr> {
    (bits != 0).then_some(Expr::from_bits(bits))
}

/// The exact integer an expression holds.
pub fn integer_of(ctx: &Ctx<'_>, e: Expr, parameter: &str) -> Result<Integer, Error> {
    match ctx.view(e)? {
        NodeView::Integer(value) => Ok(value.clone()),
        _ => Err(invalid(
            parameter,
            format!("`{parameter}` must be an integer"),
        )),
    }
}

fn mismatch(parameter: &str, expected: &str, value: &Value) -> Error {
    invalid(
        parameter,
        format!("`{parameter}` must be {expected}, not {}", describe(value)),
    )
}

pub fn describe(value: &Value) -> &'static str {
    match value {
        Value::Expr(_) => "an expression",
        Value::Bool(_) => "a bool",
        Value::Truth(_) => "a truth value",
        Value::Integer(_) => "an integer",
        Value::Text(_) => "text",
        Value::List(_) => "a list",
        Value::Certificate(_) => "a certificate",
        Value::CostFunction(_) => "an in-process callback",
        Value::Nothing => "nothing",
    }
}

/// A typed API argument from a `verin_value`.
pub trait FromValue: Sized {
    fn from_value(ctx: &Ctx<'_>, value: &Value, parameter: &str) -> Result<Self, Error>;
}

/// A typed API result as a `verin_value`.
pub trait IntoValue {
    fn into_value(self) -> Value;
}

impl FromValue for Value {
    fn from_value(_: &Ctx<'_>, value: &Value, _: &str) -> Result<Self, Error> {
        Ok(value.clone())
    }
}

impl FromValue for Expr {
    fn from_value(ctx: &Ctx<'_>, value: &Value, parameter: &str) -> Result<Expr, Error> {
        match value {
            Value::Expr(e) => Ok(*e),
            Value::Integer(integer) => ctx.integer(integer.clone()),
            other => Err(mismatch(parameter, "an expression", other)),
        }
    }
}

impl FromValue for bool {
    fn from_value(_: &Ctx<'_>, value: &Value, parameter: &str) -> Result<bool, Error> {
        match value {
            Value::Bool(flag) => Ok(*flag),
            other => Err(mismatch(parameter, "a bool", other)),
        }
    }
}

impl FromValue for Truth {
    fn from_value(_: &Ctx<'_>, value: &Value, parameter: &str) -> Result<Truth, Error> {
        match value {
            Value::Truth(truth) => Ok(*truth),
            other => Err(mismatch(parameter, "a truth value", other)),
        }
    }
}

impl FromValue for verin::Budget {
    fn from_value(ctx: &Ctx<'_>, value: &Value, parameter: &str) -> Result<Self, Error> {
        verin::Budget::from_value(ctx, value, parameter)?
            .ok_or_else(|| mismatch(parameter, "a budget", value))
    }
}

impl FromValue for Integer {
    fn from_value(ctx: &Ctx<'_>, value: &Value, parameter: &str) -> Result<Integer, Error> {
        match value {
            Value::Integer(integer) => Ok(integer.clone()),
            Value::Expr(e) => integer_of(ctx, *e, parameter),
            other => Err(mismatch(parameter, "an integer", other)),
        }
    }
}

impl FromValue for verin::CustomMethod {
    fn from_value(ctx: &Ctx<'_>, value: &Value, parameter: &str) -> Result<Self, Error> {
        Vec::<Expr>::from_value(ctx, value, parameter).map(verin::CustomMethod::rules)
    }
}

impl FromValue for Cost {
    fn from_value(ctx: &Ctx<'_>, value: &Value, parameter: &str) -> Result<Cost, Error> {
        let pairs = Vec::<(Expr, Integer)>::from_value(ctx, value, parameter)?;
        Ok(Cost::Weights(pairs))
    }
}

impl FromValue for String {
    fn from_value(_: &Ctx<'_>, value: &Value, parameter: &str) -> Result<String, Error> {
        match value {
            Value::Text(text) => Ok(text.clone()),
            other => Err(mismatch(parameter, "text", other)),
        }
    }
}

impl FromValue for Certificate {
    fn from_value(_: &Ctx<'_>, value: &Value, parameter: &str) -> Result<Certificate, Error> {
        match value {
            Value::Certificate(certificate) => Ok((**certificate).clone()),
            other => Err(mismatch(parameter, "a certificate", other)),
        }
    }
}

impl<T: FromValue> FromValue for Vec<T> {
    fn from_value(ctx: &Ctx<'_>, value: &Value, parameter: &str) -> Result<Vec<T>, Error> {
        match value {
            Value::List(items) => items
                .iter()
                .map(|item| T::from_value(ctx, item, parameter))
                .collect(),
            other => Err(mismatch(parameter, "a list", other)),
        }
    }
}

impl<T: FromValue> FromValue for Option<T> {
    fn from_value(ctx: &Ctx<'_>, value: &Value, parameter: &str) -> Result<Option<T>, Error> {
        match value {
            Value::Nothing => Ok(None),
            other => T::from_value(ctx, other, parameter).map(Some),
        }
    }
}

/// A "from: to" pair: a two-item list.
impl<A: FromValue, B: FromValue> FromValue for (A, B) {
    fn from_value(ctx: &Ctx<'_>, value: &Value, parameter: &str) -> Result<(A, B), Error> {
        match value {
            Value::List(items) if items.len() == 2 => Ok((
                A::from_value(ctx, &items[0], parameter)?,
                B::from_value(ctx, &items[1], parameter)?,
            )),
            other => Err(mismatch(parameter, "a pair (a list of two items)", other)),
        }
    }
}

impl IntoValue for verin::IncompletePart {
    fn into_value(self) -> Value {
        self.into_value()
    }
}

impl IntoValue for Expr {
    fn into_value(self) -> Value {
        Value::Expr(self)
    }
}

impl IntoValue for bool {
    fn into_value(self) -> Value {
        Value::Bool(self)
    }
}

impl IntoValue for Truth {
    fn into_value(self) -> Value {
        Value::Truth(self)
    }
}

impl IntoValue for Integer {
    fn into_value(self) -> Value {
        Value::Integer(self)
    }
}

impl IntoValue for String {
    fn into_value(self) -> Value {
        Value::Text(self)
    }
}

impl IntoValue for Certificate {
    fn into_value(self) -> Value {
        Value::Certificate(Box::new(self))
    }
}

impl IntoValue for () {
    fn into_value(self) -> Value {
        Value::Nothing
    }
}

impl<T: IntoValue> IntoValue for Vec<T> {
    fn into_value(self) -> Value {
        Value::List(self.into_iter().map(IntoValue::into_value).collect())
    }
}

impl<T: IntoValue> IntoValue for Option<T> {
    fn into_value(self) -> Value {
        match self {
            Some(inner) => inner.into_value(),
            None => Value::Nothing,
        }
    }
}

/// A required choice: 0 (absent) is not allowed.
pub fn required<T>(value: Option<T>, parameter: &str) -> Result<T, Error> {
    value.ok_or_else(|| {
        invalid(
            parameter,
            format!("`{parameter}` needs one of its choices; 0 means absent"),
        )
    })
}

/// A required `verin_value` argument as the typed API's type.
pub fn required_from<T: FromValue>(
    ctx: &Ctx<'_>,
    value: Option<&Value>,
    parameter: &str,
) -> Result<T, Error> {
    match value {
        Some(value) => T::from_value(ctx, value, parameter),
        None => Err(invalid(
            parameter,
            format!("`{parameter}` is NULL, but it is required"),
        )),
    }
}

/// An optional `verin_value` argument: null or a nothing value is absent.
#[allow(dead_code)] // until an operation declares this type
pub fn optional_from<T: FromValue>(
    ctx: &Ctx<'_>,
    value: Option<&Value>,
    parameter: &str,
) -> Result<Option<T>, Error> {
    match value {
        None | Some(Value::Nothing) => Ok(None),
        Some(value) => T::from_value(ctx, value, parameter).map(Some),
    }
}
