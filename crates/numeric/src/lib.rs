//! Exact numeric literals, correctly rounded values, and guaranteed enclosures.

mod arithmetic;
mod compact_enclosure;
mod decimal_powers;
mod display;
mod evaluate;
mod input;
mod literal;
mod power_tails;
mod precision;
mod rectangle;
mod short_dyadic;
mod summation;
mod value;

#[doc(hidden)]
pub use arithmetic::{Arithmetic, binary as rounded_binary};
#[doc(hidden)]
pub use rectangle::COMPLEX_INTERVAL;
#[doc(hidden)]
pub use value::{APPROXIMATION, FLOAT};

use verin_kernel::{Ctx, Error, ErrorKind, RegistrationError, RegistryBuilder, Value};

pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    value::register(builder)?;
    rectangle::register(builder)?;
    builder.operation("exact", exact)?;
    builder.operation("float", float)?;
    builder.operation("float_bits", float_bits)?;
    builder.operation_with_structural_query("numeric", numeric)?;
    builder.operation("enclosure", enclosure)?;
    builder.operation("complex_interval", rectangle::construct)?;
    builder.operation("complex_interval_real", rectangle::real)?;
    builder.operation("complex_interval_imaginary", rectangle::imaginary)
}

fn exact(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Text(text)] = arguments else {
        return Err(invalid("value", "exact takes one decimal literal"));
    };
    ctx.rational(literal::parse(ctx, text, "value")?)
        .map(Value::Expr)
}

fn float(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [value, digits, bits, read_as] = arguments else {
        return Err(invalid(
            "value",
            "Float takes a value and precision options",
        ));
    };
    let precision = precision::Precision::of(ctx, digits, bits)?;
    input::rounded(ctx, value, read_as, precision).map(Value::Expr)
}

fn float_bits(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(value)] = args else {
        return Err(invalid("value", "expected a Float"));
    };
    let bits = value::float_bits(ctx, *value)?;
    Ok(Value::Integer(verin_kernel::Integer::from_u64(bits)))
}

fn numeric(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(value), digits, bits] = arguments else {
        return Err(invalid(
            "expression",
            "numeric takes a real or complex expression and precision options",
        ));
    };
    let precision = precision::Precision::of(ctx, digits, bits)?;
    value::approximation(ctx, *value, precision).map(Value::Expr)
}

fn enclosure(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(value)] = arguments else {
        return Err(invalid("approximation", "an Approximation is required"));
    };
    value::enclosure(ctx, *value).map(Value::Expr)
}

fn invalid(parameter: &str, message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}

/// Exact stored value without widening a potentially large exponent.
#[doc(hidden)]
pub use verin_arithmetic::Dyadic;

#[doc(hidden)]
pub fn float_dyadic(
    ctx: &Ctx<'_>,
    expression: verin_kernel::Expr,
) -> Result<Option<Dyadic>, Error> {
    value::read_float(ctx, expression)
}

/// Exact stored ratio, for a binding's explicit conversion to a host float.
#[doc(hidden)]
pub fn float_ratio(
    ctx: &Ctx<'_>,
    expression: verin_kernel::Expr,
) -> Result<verin_arithmetic::Rational, Error> {
    let dyadic =
        value::read_float(ctx, expression)?.ok_or_else(|| invalid("value", "expected a Float"))?;
    value::check_rational_size(&dyadic)?;
    Ok(dyadic.to_rational())
}
