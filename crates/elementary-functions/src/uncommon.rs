//! The haversine-family heads keep their written form. Their definitions
//! are also used by the numerical evaluator and the simplification method.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, ErrorKind, Facts, Implementation, Integer, PropertyKey,
    PropertyValue, Rational, RegistrationError, RegistryBuilder, Value,
};

use crate::{descriptor, facts, names::Named};

pub(super) fn register(
    builder: &mut RegistryBuilder,
    total: PropertyKey,
) -> Result<(), RegistrationError> {
    let definition = builder.property_key("elementary_definition");
    for (name, rule, entire) in [
        ("haversine", haversine as Implementation, true),
        ("versine", versine, true),
        ("inverse_haversine", inverse, false),
        ("gudermannian", gudermannian, false),
    ] {
        let function = builder.function(descriptor(name, 1, None, Some(domain)))?;
        builder.function_property(function, definition, PropertyValue::Native(rule))?;
        if entire {
            builder.function_property(function, total, PropertyValue::Flag(true))?;
        }
    }
    Ok(())
}

fn domain(ctx: &Ctx<'_>, _: verin_kernel::FunctionId, args: &[verin_kernel::Expr]) -> Facts {
    // These functions take finite complex scalars. Definedness for the
    // non-entire heads comes from the definition, not from a TOTAL flag.
    let [z] = args else {
        return Facts::default();
    };
    if ctx.facts(*z).is_ok_and(|f| facts::eligible(&f)) {
        facts::with_bits(0, 0)
    } else {
        Facts::default()
    }
}

fn input(args: &[Value]) -> Result<verin_kernel::Expr, Error> {
    match args {
        [Value::Expr(z)] => Ok(*z),
        _ => Err(Error::new(
            ErrorKind::Internal,
            "an elementary definition takes one expression",
        )),
    }
}

fn half(ctx: &Ctx<'_>, z: verin_kernel::Expr) -> Result<verin_kernel::Expr, Error> {
    let half = Rational::new(Integer::ONE, Integer::from_i64(2), ctx.run())?;
    ctx.multiply(ctx.rational(half)?, z)
}

fn haversine(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let u = half(ctx, input(args)?)?;
    let sin = ctx.construct_builtin(B::Sin, &[u])?;
    Ok(Value::Expr(
        ctx.power(sin, ctx.integer(Integer::from_i64(2))?)?,
    ))
}

fn versine(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let Value::Expr(term) = haversine(ctx, args)? else {
        unreachable!()
    };
    Ok(Value::Expr(
        ctx.multiply(ctx.integer(Integer::from_i64(2))?, term)?,
    ))
}

fn inverse(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let root = ctx.construct_builtin(B::Sqrt, &[input(args)?])?;
    let arcsin = Named::Arcsin.call(ctx, &[root])?;
    Ok(Value::Expr(
        ctx.multiply(ctx.integer(Integer::from_i64(2))?, arcsin)?,
    ))
}

fn gudermannian(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let u = half(ctx, input(args)?)?;
    let tanh = Named::Tanh.call(ctx, &[u])?;
    let angle = Named::Arctan.call(ctx, &[tanh])?;
    Ok(Value::Expr(
        ctx.multiply(ctx.integer(Integer::from_i64(2))?, angle)?,
    ))
}
