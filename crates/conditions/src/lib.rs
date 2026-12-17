//! always, sometimes, allows, and assume.
//!
//! Only `equal_to` exists so far: it builds the `Equal` condition without
//! deciding it.

use cedar_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, RegistrationError, RegistryBuilder, Value,
};

pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation("equal_to", equal_to)
}

fn equal_to(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    match arguments {
        [Value::Expr(left), Value::Expr(right)] => Ok(Value::Expr(
            ctx.construct_builtin(BuiltinFunction::Equal, &[*left, *right])?,
        )),
        _ => Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "other".into(),
            },
            "equal_to takes two expressions",
        )),
    }
}
