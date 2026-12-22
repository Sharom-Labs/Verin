//! The generic entry point, `verin_operation_call`, and the description of
//! every declared operation it reads (generated: names, parameter names,
//! type spellings, and defaults), which `verin_declared_operation_*` also hands to
//! programs that wrap Verin from the declarations.

use std::collections::HashMap;
use std::ffi::CStr;
use std::sync::OnceLock;

use verin::{Ctx, Error, ErrorKind, Integer, ParameterType, Value};

use crate::raw::invalid;
use crate::values::integer_of;

/// One declared operation, as the C API describes it.
pub struct OperationInfo {
    pub name: &'static CStr,
    pub parameters: &'static [ParameterInfo],
    /// The result type's spelling.
    pub result: &'static CStr,
}

pub struct ParameterInfo {
    pub name: &'static CStr,
    /// The type's spelling: `expression`, `list[expression]`,
    /// `optional[choice[pretty, latex, code, pretty_ascii]]`.
    pub kind: &'static CStr,
    /// `None` for a required parameter.
    pub default: Option<DefaultValue>,
}

/// An option's default, as declared.
#[derive(Clone, Copy)]
pub enum DefaultValue {
    Bool(bool),
    Integer(i64),
    /// Text, or the name of a choice.
    Text(&'static str),
    Nothing,
}

impl DefaultValue {
    pub fn value(self) -> Value {
        match self {
            DefaultValue::Bool(flag) => Value::Bool(flag),
            DefaultValue::Integer(integer) => Value::Integer(Integer::from_i64(integer)),
            DefaultValue::Text(text) => Value::Text(text.to_owned()),
            DefaultValue::Nothing => Value::Nothing,
        }
    }
}

/// Every declared operation, in declaration order. Flatten the generated
/// area slices at compile time so even the first name query only reads data.
pub fn all() -> &'static [&'static OperationInfo] {
    const AREAS: &[&[OperationInfo]] = crate::generated::OPERATIONS;
    const COUNT: usize = {
        let mut count = 0;
        let mut area = 0;
        while area < AREAS.len() {
            count += AREAS[area].len();
            area += 1;
        }
        count
    };
    static ALL: [&OperationInfo; COUNT] = {
        let mut items = [&AREAS[0][0]; COUNT];
        let mut area = 0;
        let mut i = 0;
        while area < AREAS.len() {
            let mut j = 0;
            while j < AREAS[area].len() {
                items[i] = &AREAS[area][j];
                i += 1;
                j += 1;
            }
            area += 1;
        }
        items
    };
    &ALL
}

pub(crate) fn by_name(name: &str) -> Option<&'static OperationInfo> {
    static BY_NAME: OnceLock<HashMap<&'static str, &'static OperationInfo>> = OnceLock::new();
    BY_NAME
        .get_or_init(|| {
            all()
                .iter()
                .map(|info| (info.name.to_str().unwrap_or_default(), *info))
                .collect()
        })
        .get(name)
        .copied()
}

/// Calls the operation `name` with arguments in declaration order; options
/// left off the end take their declared defaults. Each argument is checked
/// against its declared type, with integers accepted for expressions and
/// integer expressions for integers. An undeclared name raises
/// `UnknownName` with suggestions.
pub fn call(
    ctx: &verin::Resumable<'_, '_>,
    name: &str,
    arguments: &[&Value],
    budget: verin::CallBudget,
) -> Result<Value, Error> {
    let (Some(info), Some(signature)) = (by_name(name), verin::operation_signature(name)) else {
        if ctx.operation(name).is_none()
            && let Some(preferred) = verin_hints::elementary_name(name)
            && ctx
                .operation(verin_hints::elementary_lookup_name(preferred))
                .is_some()
        {
            return Err(Error::new(
                ErrorKind::UnknownName {
                    name: name.to_owned(),
                    suggestions: vec![preferred.to_owned()],
                },
                format!("there is no operation named '{name}'; did you mean '{preferred}'?"),
            ));
        }
        let values: Vec<Value> = arguments.iter().map(|value| (*value).clone()).collect();
        return ctx.call_named(name, &values);
    };
    if arguments.len() > info.parameters.len() {
        return Err(invalid(
            "arguments",
            format!(
                "`{name}` takes at most {} arguments, but {} were given",
                info.parameters.len(),
                arguments.len()
            ),
        ));
    }
    let mut values = Vec::with_capacity(info.parameters.len());
    for (index, (parameter, kind)) in info.parameters.iter().zip(signature.parameters).enumerate() {
        let parameter_name = parameter.name.to_str().unwrap_or_default();
        let value = match (arguments.get(index), parameter.default) {
            (Some(argument), _) => convert(ctx, argument, *kind, parameter, parameter_name)?,
            (None, Some(default)) => default.value(),
            (None, None) => {
                return Err(invalid(
                    parameter_name,
                    format!("`{name}` needs `{parameter_name}`, which has no default"),
                ));
            }
        };
        values.push(value);
    }
    match ctx.operation(name) {
        Some(operation) => {
            let result = ctx.operation_outcome(operation, &values, budget)?;
            let kind = if signature.result == verin::CallResultKind::Expression {
                verin::CallResultKind::Expression
            } else {
                verin::CallResultKind::Other
            };
            result.into_typed(ctx, kind)
        }
        None => ctx.call_named(name, &values),
    }
}

fn convert(
    ctx: &Ctx<'_>,
    value: &Value,
    kind: ParameterType,
    parameter: &ParameterInfo,
    name: &str,
) -> Result<Value, Error> {
    const EXPRESSION: ParameterType = ParameterType::Expression;
    const ROW: ParameterType = ParameterType::List(&EXPRESSION);
    let converted = match (kind, value) {
        (ParameterType::RingNames, Value::Text(_)) => value.clone(),
        (ParameterType::RingNames, Value::List(_)) => convert(
            ctx,
            value,
            ParameterType::List(&ParameterType::Text),
            parameter,
            name,
        )?,
        (ParameterType::RingValues, Value::List(_)) => convert(
            ctx,
            value,
            ParameterType::Mapping(&EXPRESSION, &EXPRESSION),
            parameter,
            name,
        )?,
        (ParameterType::MatrixInput, Value::List(_)) => {
            convert(ctx, value, ParameterType::List(&ROW), parameter, name)?
        }
        (ParameterType::ExpressionOrTuple, Value::List(_)) => {
            convert(ctx, value, ROW, parameter, name)?
        }
        (
            ParameterType::RingValues
            | ParameterType::MatrixInput
            | ParameterType::ExpressionOrTuple,
            _,
        ) => convert(ctx, value, EXPRESSION, parameter, name)?,
        (
            ParameterType::Expression | ParameterType::Condition | ParameterType::PatternMatch,
            Value::Expr(_),
        )
        | (ParameterType::UnitTarget, Value::Expr(_) | Value::Text(_))
        | (ParameterType::FloatInput, Value::Expr(_) | Value::Text(_) | Value::List(_))
        | (ParameterType::Integer, Value::Integer(_))
        | (ParameterType::Bool, Value::Bool(_))
        | (ParameterType::Truth, Value::Truth(_))
        | (ParameterType::Text | ParameterType::DecimalLiteral, Value::Text(_))
        | (ParameterType::Certificate, Value::Certificate(_))
        | (ParameterType::Nothing | ParameterType::Optional(_), Value::Nothing) => value.clone(),
        (
            ParameterType::Expression | ParameterType::Condition | ParameterType::FloatInput,
            Value::Integer(integer),
        ) => Value::Expr(ctx.integer(integer.clone())?),
        (ParameterType::Budget, Value::List(_)) => value.clone(),
        (ParameterType::RewriteMethod, Value::List(_)) => convert(
            ctx,
            value,
            ParameterType::List(&ParameterType::Expression),
            parameter,
            name,
        )?,
        (ParameterType::Cost, Value::List(_)) => {
            crate::values::FromValue::from_value(ctx, value, name).map(verin::Cost::into_value)?
        }
        (ParameterType::Integer, Value::Expr(e)) => Value::Integer(integer_of(ctx, *e, name)?),
        (ParameterType::Choice(choices), Value::Text(text)) => {
            if !choices.contains(&text.as_str()) {
                return Err(invalid(
                    name,
                    format!(
                        "there is no choice '{text}' for `{name}`; the choices are {}",
                        choices
                            .iter()
                            .map(|choice| format!("'{choice}'"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                ));
            }
            value.clone()
        }
        (ParameterType::Optional(inner), _) => convert(ctx, value, *inner, parameter, name)?,
        (ParameterType::List(inner), Value::List(items)) => Value::List(
            items
                .iter()
                .map(|item| convert(ctx, item, *inner, parameter, name))
                .collect::<Result<_, _>>()?,
        ),
        (ParameterType::Mapping(from, to), Value::List(pairs)) => Value::List(
            pairs
                .iter()
                .map(|pair| match pair {
                    Value::List(items) if items.len() == 2 => Ok(Value::List(vec![
                        convert(ctx, &items[0], *from, parameter, name)?,
                        convert(ctx, &items[1], *to, parameter, name)?,
                    ])),
                    _ => Err(mismatch(parameter, name, pair)),
                })
                .collect::<Result<_, _>>()?,
        ),
        _ => return Err(mismatch(parameter, name, value)),
    };
    Ok(converted)
}

fn mismatch(parameter: &ParameterInfo, name: &str, value: &Value) -> Error {
    invalid(
        name,
        format!(
            "`{name}` is {}, but its type is {}",
            crate::values::describe(value),
            parameter.kind.to_str().unwrap_or_default()
        ),
    )
}
