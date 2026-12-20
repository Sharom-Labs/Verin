//! The first plug-in: dimensions, quantities, and SI units. Nothing here is
//! in the kernel; the crate registers through `RegistryBuilder` like any
//! area:
//!
//! - the `dimension` fact slot ([`checks`]): a node's dimension, computed
//!   when it is built, and dimension errors at construction;
//! - `Unit(code)`, the unit atoms, with the SI catalogue;
//! - `Quantities(kind, values)`, the set a `quantity=` symbol belongs to;
//! - the operations `unit`, `quantity_kind`, `unit_catalogue`, and
//!   `convert_units`.
//!
//! See docs/design/units.md.

mod atoms;
mod catalogue;
mod certify;
pub mod checks;
mod conversion;
pub mod dimension;
mod hooks;
mod kinds;
mod nominal;
mod offset;
mod operations;
mod quantities;
mod suggest;
mod tag;

use verin_kernel::{Ctx, Error, Expr, RegistrationError, RegistryBuilder};

pub use checks::dimension_of;
pub use conversion::convert_units;
pub use dimension::Dimension;
pub use nominal::Nominal;
pub use offset::{temperature_at, temperature_difference};

/// The operations this crate implements, by exact name.
pub const OPERATIONS: &[&str] = &[
    "unit",
    "nominal",
    "quantity_kind",
    "unit_catalogue",
    "convert_units",
    "as_kind",
    "temperature_at",
    "temperature_difference",
];

/// Registers the dimension slot, the unit and quantity-set functions, and
/// the units operations.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    checks::register(builder)?;
    let carrier = atoms::register(builder)?;
    hooks::register(builder, carrier)?;
    quantities::register(builder)?;
    tag::register(builder)?;
    offset::register(builder)?;
    operations::register(builder)?;
    certify::register(builder)
}

/// The unit atom with this exact symbol (`"km"`, `"μs"`), raising with the
/// closest names otherwise.
pub fn unit(ctx: &Ctx<'_>, name: &str) -> Result<Expr, Error> {
    atoms::atom(ctx, catalogue::lookup(name)?)
}

/// The set of quantities of the kind with this exact name (`"mass"`), with
/// the kind's default values: the domain of a `quantity=` symbol.
/// `"mass.difference"` is the signed kind, whose values are all reals.
pub fn quantity_kind(ctx: &Ctx<'_>, name: &str) -> Result<Expr, Error> {
    quantities::kind_set_named(ctx, name)
}

/// Whether this expression is an affine scale rather than a multiplicative unit.
pub fn is_offset_scale(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(atoms::unit_of(ctx, e)?
        .is_some_and(|unit| matches!(unit.entry.scale, catalogue::Scale::Offset { .. })))
}
