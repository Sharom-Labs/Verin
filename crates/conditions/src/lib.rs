//! Conditions and the operations on them: equal_to, always, sometimes,
//! allows, and assume.
//!
//! Building a condition never implicitly quantifies it.

mod assume;
mod equal_to;
mod relations;

#[doc(hidden)]
pub use assume::refine_guarded;

use verin_kernel::{RegistrationError, RegistryBuilder};

/// The operations [`register`] adds, for registries built from a subset of
/// crates (tests): pass them to `RegistryBuilder::finish`.
pub const OPERATIONS: &[&str] = &[
    "distribute_piecewise",
    "equal_to",
    "not_equal_to",
    "less_than",
    "less_than_or_equal_to",
    "greater_than",
    "greater_than_or_equal_to",
    "element_of",
    "implies",
    "always",
    "sometimes",
    "allows",
    "assume",
];

/// Registers this area's operations.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    equal_to::register(builder)?;
    relations::register(builder)?;
    verin_core_functions::register_piecewise_distribution(builder)?;
    assume::register(builder)
}
