//! The operations that build the calls: `magnitude` (Python's `abs(x)`
//! and `x.magnitude()`), `conjugate`, `real_part`, `imaginary_part`,
//! `sign`, and `phase`.

use cedar_kernel::{Ctx, Error, ErrorKind, RegistrationError, RegistryBuilder, Value};

use super::{Component, build};

/// The operations [`register`] adds.
pub(crate) const OPERATIONS: &[&str] = &[
    "magnitude",
    "conjugate",
    "real_part",
    "imaginary_part",
    "sign",
    "phase",
];

fn call(ctx: &Ctx<'_>, arguments: &[Value], part: Component, name: &str) -> Result<Value, Error> {
    match arguments {
        [Value::Expr(argument)] => Ok(Value::Expr(build(ctx, part, *argument)?)),
        _ => Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "expression".into(),
            },
            format!("{name} takes one expression"),
        )),
    }
}

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation("magnitude", |ctx, arguments| {
        call(ctx, arguments, Component::Magnitude, "magnitude")
    })?;
    builder.operation("conjugate", |ctx, arguments| {
        call(ctx, arguments, Component::Conjugate, "conjugate")
    })?;
    builder.operation("real_part", |ctx, arguments| {
        call(ctx, arguments, Component::RealPart, "real_part")
    })?;
    builder.operation("imaginary_part", |ctx, arguments| {
        call(ctx, arguments, Component::ImaginaryPart, "imaginary_part")
    })?;
    builder.operation("sign", |ctx, arguments| {
        call(ctx, arguments, Component::Sign, "sign")
    })?;
    builder.operation("phase", |ctx, arguments| {
        call(ctx, arguments, Component::Phase, "phase")
    })
}
