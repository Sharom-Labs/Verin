//! The public operations (declared in `verin-declarations`, area `units`).

use verin_kernel::{Ctx, Error, ErrorKind, Expr, RegistrationError, RegistryBuilder, Value};

use crate::{atoms, catalogue, conversion, kinds, quantities};

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation("unit", unit)?;
    builder.operation("nominal", |ctx, args| {
        let name = text(args, 0, "name")?;
        crate::nominal::quantity_named(ctx, name)?
            .map(Value::Expr)
            .ok_or_else(|| invalid("name", &format!("unknown IAU nominal constant '{name}'; use a full name such as 'solar_mass_parameter'")))
    })?;
    builder.operation("quantity_kind", quantity_kind)?;
    builder.operation("unit_catalogue", unit_catalogue)?;
    builder.operation("convert_units", convert_units)?;
    builder.operation("as_kind", |ctx, args| {
        Ok(Value::Expr(crate::tag::as_kind(
            ctx,
            expression(args, 0, "expression")?,
            expression(args, 1, "kind")?,
        )?))
    })?;
    builder.operation("temperature_at", |ctx, args| {
        Ok(Value::Expr(crate::temperature_at(
            ctx,
            expression(args, 0, "scale")?,
            expression(args, 1, "value")?,
        )?))
    })?;
    builder.operation("temperature_difference", |ctx, args| {
        Ok(Value::Expr(crate::temperature_difference(
            ctx,
            expression(args, 0, "scale")?,
            expression(args, 1, "value")?,
        )?))
    })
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
    Ok(Value::Expr(quantities::kind_set_named(ctx, name)?))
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
    rows.extend(
        kinds::KINDS
            .iter()
            .filter(|kind| !kind.name.contains('.'))
            .map(|kind| {
                Value::List(vec![
                    Value::Text(String::new()),
                    Value::Text(kind.name.to_string()),
                ])
            }),
    );
    Ok(Value::List(rows))
}

fn convert_units(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let value = expression(arguments, 0, "expression")?;
    let result = match arguments.get(1) {
        Some(Value::Text(name)) => conversion::to_system(ctx, value, name)?,
        Some(Value::Expr(target)) => conversion::convert_units(ctx, value, *target)?,
        _ => {
            return Err(invalid(
                "target",
                "use a unit expression or a units system module as the target",
            ));
        }
    };
    Ok(Value::Expr(result))
}
