//! Enclosure hooks of the inverse trigonometric and hyperbolic functions.

use cedar_kernel::{Ctx, Error, Value};

use super::{
    decode, encode, hyperbolic, inverse_hyperbolic, inverse_hyperbolic_tangent,
    inverse_trigonometric, invalid, point_angle, precision, unary,
};

pub(crate) fn arcsin(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, inverse_trigonometric::arcsin)
}

pub(crate) fn arccos(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, inverse_trigonometric::arccos)
}

pub(crate) fn arctan(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, inverse_hyperbolic_tangent::arctan)
}

/// `arctan2(y, x)`: the precision and two boxes.
pub(crate) fn arctan2(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let bits = precision(arguments.first())?;
    let [_, y, x] = arguments else {
        return Err(invalid("expected the precision and two arguments"));
    };
    let value = point_angle::arctan2(&decode(y)?, &decode(x)?, bits, ctx.run())?;
    Ok(encode(&value))
}

pub(crate) fn sinh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, hyperbolic::sinh)
}

pub(crate) fn cosh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, hyperbolic::cosh)
}

pub(crate) fn tanh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, hyperbolic::tanh)
}

pub(crate) fn arsinh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, inverse_hyperbolic::arsinh)
}

pub(crate) fn arcosh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, inverse_hyperbolic::arcosh)
}

pub(crate) fn artanh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, inverse_hyperbolic_tangent::artanh)
}
