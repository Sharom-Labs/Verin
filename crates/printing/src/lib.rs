//! Printing: the one-line Unicode form (`str`), the code form (`repr`), and
//! LaTeX source, and two-dimensional terminal layout, behind `to_text`.
//!
//! The one-line, code, and LaTeX forms append to one `String`; the pretty
//! form composes terminal cells. Output depends on structure. Holds print transparently except in the code form, and
//! pending values are forced.

mod code;
mod derivatives;
mod form;
mod latex;
mod names;
mod numbers;
mod numeric_value;
mod one_line;
mod operators;
mod piecewise;
mod pretty;
mod rings;
mod structure;
mod units;

use verin_kernel::{Ctx, Error, ErrorKind, Expr, RegistrationError, RegistryBuilder, Value};

pub use form::Form;

/// The operation names installed by [`register`].
pub const OPERATIONS: &[&str] = &["to_text", "to_python"];

/// Registers the text and executable Python printers.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation("to_text", to_text_operation)?;
    builder.operation("to_python", to_python_operation)
}

/// Marks the bundled registry so missing LaTeX for any of its registered
/// heads is an error, not a fallback. Custom registries use `register`.
#[doc(hidden)]
pub fn register_standard(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.property_key(latex::REQUIRE_SPELLING);
    register(builder)
}

/// Appends `expression` in `form` to `out`. The fast path for bindings that
/// print without going through the dispatch table.
pub fn write_text(
    ctx: &Ctx<'_>,
    expression: Expr,
    form: Form,
    out: &mut String,
) -> Result<(), Error> {
    let expression = ctx.force_tree(expression)?;
    let expression = ctx
        .incomplete_best_info(expression)?
        .map_or(expression, |best| best.value);
    match form {
        Form::OneLine => one_line::write(ctx, expression, out),
        Form::Code => code::write(ctx, expression, out),
        Form::Latex => latex::write(ctx, expression, out),
        Form::Pretty => pretty::write(ctx, expression, out),
    }
}

fn to_text_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(expression), form] = arguments else {
        return Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "expression".into(),
            },
            "to_text takes an expression and an optional form",
        ));
    };
    let form = Form::from_value(form)?;
    let mut out = String::new();
    write_text(ctx, *expression, form, &mut out)?;
    Ok(Value::Text(out))
}

fn to_python_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(expression)] = arguments else {
        return Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "expression".into(),
            },
            "to_python takes an expression",
        ));
    };
    code::script::render(ctx, *expression).map(Value::Text)
}
