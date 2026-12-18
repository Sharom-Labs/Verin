//! Exact numeric literals, correctly rounded values, and guaranteed enclosures.

mod literal;

use verin_kernel::{Ctx, Error, ErrorKind, RegistrationError, RegistryBuilder, Value};

pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation("exact", exact)
}

fn exact(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Text(text)] = arguments else {
        return Err(invalid("text", "exact takes one decimal literal as text"));
    };
    ctx.rational(literal::parse(ctx, text)?).map(Value::Expr)
}

fn invalid(parameter: &str, message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}
