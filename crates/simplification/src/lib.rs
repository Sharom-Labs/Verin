//! The simplify framework.
//!
//! NOTE (slice placeholder): `simplify` returns its input unchanged. The
//! claim ("the result equals the input wherever the input is defined, and
//! keeps its conditions") holds trivially. It exists so the registry can
//! finish with every declared operation implemented; the real framework
//! replaces the body of [`simplify`], not its registration.

use cedar_kernel::{Ctx, Error, ErrorKind, RegistrationError, RegistryBuilder, Value};

pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation("simplify", simplify)
}

fn simplify(_ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    match arguments {
        [Value::Expr(expression)] => Ok(Value::Expr(*expression)),
        _ => Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "expression".into(),
            },
            "simplify takes one expression",
        )),
    }
}
