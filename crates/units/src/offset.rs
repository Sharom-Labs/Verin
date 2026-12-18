//! Offset scales (°C): values are built explicitly, never by multiplying
//! (`20·celsius` raises). Once built, a temperature is stored in kelvin, so
//! ordinary arithmetic is right: k_B·T, n·R·T, and averages all work.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, Integer, Rational};

use crate::atoms::{self, unit_of};
use crate::catalogue::{self, Scale};

/// The temperature `value` degrees on the offset scale `scale`:
/// `temperature_at(celsius, 20)` is `5863/20·K`.
pub fn temperature_at(ctx: &Ctx<'_>, scale: Expr, value: Expr) -> Result<Expr, Error> {
    let offset = offset_of(ctx, scale)?;
    let kelvin = atoms::atom(ctx, catalogue::lookup("K")?)?;
    ctx.multiply(ctx.add(value, offset)?, kelvin)
}

/// A change of `value` degrees on the scale `scale`, with no offset:
/// `temperature_difference(celsius, 5)` is `5·K`.
pub fn temperature_difference(ctx: &Ctx<'_>, scale: Expr, value: Expr) -> Result<Expr, Error> {
    offset_of(ctx, scale)?;
    let kelvin = atoms::atom(ctx, catalogue::lookup("K")?)?;
    ctx.multiply(value, kelvin)
}

fn offset_of(ctx: &Ctx<'_>, scale: Expr) -> Result<Expr, Error> {
    match unit_of(ctx, scale)?.map(|unit| unit.entry.scale) {
        Some(Scale::Offset {
            numerator,
            denominator,
        }) => ctx.rational(Rational::new(
            Integer::from_i128(numerator),
            Integer::from_i128(denominator),
            ctx.run(),
        )?),
        _ => Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "scale".into(),
            },
            "only offset scales (celsius) build temperatures this way; multiply other units directly, as in 300·K",
        )),
    }
}
