//! The relation builders other than `equal_to`: `not_equal_to`,
//! `less_than`, `less_than_or_equal_to`, `greater_than`,
//! `greater_than_or_equal_to`, `element_of`, and `implies`. Each builds its
//! condition without deciding it.

use cedar_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, RegistrationError, RegistryBuilder, Value,
};

/// Each operation, the built-in it constructs, and its second parameter.
const RELATIONS: &[(&str, BuiltinFunction, &str)] = &[
    ("not_equal_to", BuiltinFunction::NotEqual, "other"),
    ("less_than", BuiltinFunction::Less, "other"),
    (
        "less_than_or_equal_to",
        BuiltinFunction::LessOrEqual,
        "other",
    ),
    ("greater_than", BuiltinFunction::Greater, "other"),
    (
        "greater_than_or_equal_to",
        BuiltinFunction::GreaterOrEqual,
        "other",
    ),
    ("element_of", BuiltinFunction::Element, "set"),
    ("implies", BuiltinFunction::Implies, "other"),
];

pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation("not_equal_to", |ctx, arguments| build(ctx, arguments, 0))?;
    builder.operation("less_than", |ctx, arguments| build(ctx, arguments, 1))?;
    builder.operation("less_than_or_equal_to", |ctx, arguments| {
        build(ctx, arguments, 2)
    })?;
    builder.operation("greater_than", |ctx, arguments| build(ctx, arguments, 3))?;
    builder.operation("greater_than_or_equal_to", |ctx, arguments| {
        build(ctx, arguments, 4)
    })?;
    builder.operation("element_of", |ctx, arguments| build(ctx, arguments, 5))?;
    builder.operation("implies", |ctx, arguments| build(ctx, arguments, 6))
}

fn build(ctx: &Ctx<'_>, arguments: &[Value], index: usize) -> Result<Value, Error> {
    let (name, function, second) = RELATIONS[index];
    match arguments {
        [Value::Expr(left), Value::Expr(right)] => Ok(Value::Expr(
            ctx.construct_builtin(function, &[*left, *right])?,
        )),
        _ => Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: second.into(),
            },
            format!("{name} takes two expressions"),
        )),
    }
}
