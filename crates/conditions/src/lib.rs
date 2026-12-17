//! Conditions and the operations on them: equal_to, always, sometimes,
//! allows, and assume.
//!
//! So far: `equal_to` (builds the `Equal` condition without deciding it) and
//! `assume`.

mod assume;
mod equal_to;

use cedar_kernel::{RegistrationError, RegistryBuilder};

/// Registers this area's operations.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    equal_to::register(builder)?;
    assume::register(builder)
}
