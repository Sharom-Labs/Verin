//! Enclosure hooks of the inverse trigonometric and hyperbolic functions
//! (placeholders: each refuses until its enclosure lands).

use cedar_arithmetic::ArithmeticError;
use cedar_kernel::{Ctx, Error, Value};

fn undecided(_ctx: &Ctx<'_>, _arguments: &[Value]) -> Result<Value, Error> {
    Err(Error::from(ArithmeticError::NotDetermined))
}

pub(crate) fn arcsin(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    undecided(ctx, arguments)
}

pub(crate) fn arccos(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    undecided(ctx, arguments)
}

pub(crate) fn arctan(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    undecided(ctx, arguments)
}

pub(crate) fn arctan2(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    undecided(ctx, arguments)
}

pub(crate) fn sinh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    undecided(ctx, arguments)
}

pub(crate) fn cosh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    undecided(ctx, arguments)
}

pub(crate) fn tanh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    undecided(ctx, arguments)
}

pub(crate) fn arsinh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    undecided(ctx, arguments)
}

pub(crate) fn arcosh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    undecided(ctx, arguments)
}

pub(crate) fn artanh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    undecided(ctx, arguments)
}
