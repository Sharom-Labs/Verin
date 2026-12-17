//! Conditions and the operations on them: equal_to, always, sometimes,
//! allows, and assume.
//!
//! So far: `equal_to` and the other relation builders (each builds its
//! condition without deciding it), and `assume`.

mod assume;
mod equal_to;
mod relations;

use cedar_kernel::{RegistrationError, RegistryBuilder};

/// Registers this area's operations.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    equal_to::register(builder)?;
    relations::register(builder)?;
    assume::register(builder)
}
