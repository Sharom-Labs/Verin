//! SetExpression: domains, intervals, unions, products, membership.
//!
//! So far: the standard number sets as nullary functions, real intervals,
//! function spaces (the domains of declared undefined functions), the
//! domain-facts hook that turns a symbol's declared domain into build-time
//! facts, and the application-facts hook that gives `f(t)` the facts of
//! `f`'s codomain.

mod domain;
mod functions;
mod interval;
mod standard;

use cedar_kernel::{RegistrationError, RegistryBuilder};

/// Registers the standard sets, `Interval`, `Functions`, and the
/// domain-facts and application-facts hooks.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    standard::register(builder)?;
    interval::register(builder)?;
    functions::register(builder)?;
    builder.domain_facts(domain::facts)?;
    builder.application_facts(functions::application_facts)
}
