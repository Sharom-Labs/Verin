//! TEMPORARY stand-ins for `to_text` and `parse`, so the end-to-end slice
//! runs before `cedar-printing` and `cedar-parsing` land. Delete this module
//! (and its line in `REGISTRATIONS`) when they register the real ones; the
//! registry then fails with a duplicate operation until it is removed.
//!
//! The printer covers numbers, symbols, add, multiply, power, relations,
//! logic, other calls, and guards. `parse` always raises.

mod printer;

use cedar_kernel::{Ctx, Error, ErrorKind, RegistrationError, RegistryBuilder, Value};

use printer::{Form, Printer};

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation("to_text", to_text)?;
    builder.operation("parse", parse)
}

fn to_text(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(expression), form] = arguments else {
        return Err(invalid(
            "expression",
            "to_text takes an expression and a form",
        ));
    };
    let form = match form {
        Value::Nothing => Form::Line,
        Value::Text(name) => match name.as_str() {
            // The 2-D layout is not written yet; the one-line form stands in.
            "pretty" => Form::Line,
            "latex" => Form::Latex,
            "code" => Form::Code,
            other => {
                return Err(invalid(
                    "form",
                    &format!("unknown form '{other}'; the forms are 'pretty', 'latex', and 'code'"),
                ));
            }
        },
        _ => return Err(invalid("form", "form must be text or absent")),
    };
    let expression = ctx.force(*expression)?;
    Ok(Value::Text(Printer::new(ctx, form).top(expression)?))
}

fn parse(_ctx: &Ctx<'_>, _arguments: &[Value]) -> Result<Value, Error> {
    Err(Error::new(
        ErrorKind::Internal,
        "parsing has not landed yet (cedar-parsing is being written)",
    ))
}

fn invalid(parameter: &str, message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}
