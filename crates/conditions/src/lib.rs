//! always, sometimes, allows, and assume.

mod assume;

use cedar_kernel::{RegistrationError, RegistryBuilder};

/// Registers this area's operations.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    assume::register(builder)
}
