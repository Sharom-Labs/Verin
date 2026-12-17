//! The public operations (declared in `cedar-declarations`, area `units`).

use cedar_kernel::{Ctx, Error, ErrorKind, Expr, RegistrationError, RegistryBuilder, Value};

use crate::{atoms, catalogue, conversion, kinds, quantities};

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation("unit", unit)?;
    builder.operation("quantity_kind", quantity_kind)?;
    builder.operation("unit_catalogue", unit_catalogue)?;
    builder.operation("convert_units", convert_units)
}

fn text<'a>(arguments: &'a [Value], position: usize, parameter: &str) -> Result<&'a str, Error> {
    match arguments.get(position) {
        Some(Value::Text(text)) => Ok(text),
        _ => Err(invalid(parameter, "expected text")),
    }
}

fn expression(arguments: &[Value], position: usize, parameter: &str) -> Result<Expr, Error> {
    match arguments.get(position) {
        Some(Value::Expr(e)) => Ok(*e),
        _ => Err(invalid(parameter, "expected an expression")),
    }
}

fn invalid(parameter: &str, message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}

/// `unit("km")`: the unit atom with this exact symbol.
fn unit(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let name = text(arguments, 0, "name")?;
    Ok(Value::Expr(atoms::atom(ctx, catalogue::lookup(name)?)?))
}

/// `quantity_kind("mass")`: the set of all quantities of the kind.
fn quantity_kind(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let name = text(arguments, 0, "name")?;
    Ok(Value::Expr(quantities::kind_set(
        ctx,
        kinds::lookup(name)?,
    )?))
}

/// Every unit name with the kind whose namespace lists it (empty text for
/// none), and every kind with no units, for bindings that build the
/// `units.<kind>` namespaces.
fn unit_catalogue(_: &Ctx<'_>, _: &[Value]) -> Result<Value, Error> {
    let mut rows: Vec<Value> = catalogue::names()
        .map(|(name, unit)| {
            let kind = kinds::of_entry(unit.entry).map_or("", |kind| kind.name);
            Value::List(vec![Value::Text(name), Value::Text(kind.to_string())])
        })
        .collect();
    rows.extend(kinds::KINDS.iter().map(|kind| {
        Value::List(vec![
            Value::Text(String::new()),
            Value::Text(kind.name.to_string()),
        ])
    }));
    Ok(Value::List(rows))
}

fn convert_units(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let value = expression(arguments, 0, "expression")?;
    let target = expression(arguments, 1, "target")?;
    Ok(Value::Expr(conversion::convert_units(ctx, value, target)?))
}
