//! SetExpression: domains, intervals, unions, products, membership.
//!
//! So far: the standard number sets as nullary functions, real intervals,
//! and the domain-facts hook that turns a symbol's declared domain into
//! build-time facts.

mod domain;
mod interval;
mod standard;

use cedar_kernel::{RegistrationError, RegistryBuilder};

/// Registers the standard sets, `Interval`, and the domain-facts hook.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    standard::register(builder)?;
    interval::register(builder)?;
    builder.domain_facts(domain::facts)
}
