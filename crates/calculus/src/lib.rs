//! Calculus: `derivative` and `jacobian` so far; series and limits later.
//!
//! Differentiation is one memoized pass over the input DAG (see
//! [`derivative`](crate)); results are canonical through ordinary
//! construction and keep the input's guards plus any definedness that
//! dropping terms would lose. `cedar-checking` confirms results with an
//! independent algorithm: forward-mode Taylor arithmetic on the input at
//! sample points.

mod certificates;
mod derivative;
mod derivative_of;
mod handles;
mod jacobian;
mod matrices;

use cedar_kernel::{Error, ErrorKind, RegistrationError, RegistryBuilder};

/// The operations [`register`] adds, for registries built from a subset of
/// crates (tests): pass them to `RegistryBuilder::finish`.
pub const OPERATIONS: &[&str] = &["derivative", "jacobian"];

/// Registers this area's operations and `derivative_of`, the head of a
/// derivative of an undefined function.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    derivative_of::register(builder)?;
    builder.operation("derivative", derivative::derivative_operation)?;
    builder.operation("jacobian", jacobian::jacobian_operation)
}

pub(crate) fn invalid(parameter: &str, message: impl Into<String>) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}
