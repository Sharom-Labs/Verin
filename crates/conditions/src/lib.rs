//! Conditions and the operations on them: equal_to, always, sometimes,
//! allows, and assume.
//!
//! So far: `equal_to` and the other relation builders (each builds its
//! condition without deciding it), and `assume`.

mod assume;
mod equal_to;
mod relations;

use verin_kernel::{RegistrationError, RegistryBuilder};

/// The operations [`register`] adds, for registries built from a subset of
/// crates (tests): pass them to `RegistryBuilder::finish`.
pub const OPERATIONS: &[&str] = &[
    "equal_to",
    "not_equal_to",
    "less_than",
    "less_than_or_equal_to",
    "greater_than",
    "greater_than_or_equal_to",
    "element_of",
    "implies",
    "assume",
];

/// Registers this area's operations.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    equal_to::register(builder)?;
    relations::register(builder)?;
    assume::register(builder)
}
