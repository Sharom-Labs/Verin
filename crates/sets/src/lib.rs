//! SetExpression: domains, intervals, unions, products, membership.
//!
//! So far: the standard number sets as nullary functions, real intervals,
//! function spaces (the domains of declared undefined functions) and
//! `derivative_of`, the head of their partial derivatives, the sets of
//! solutions (`FiniteSet`, `union`, `ImageSet`), the
//! domain-facts hook that turns a symbol's declared domain into build-time
//! facts, and the application-facts hook that gives `f(t)` the facts of
//! `f`'s codomain.

mod algebra;
pub mod derivative_of;
mod domain;
pub mod finite;
mod geometry;

#[doc(hidden)]
pub const STATIC_HEAD_NOTATIONS: &[verin_kernel::StaticNotations] = &[geometry::HEAD_NOTATIONS];

#[doc(hidden)]
pub const STATIC_NOTATIONS: &[verin_kernel::StaticNotations] =
    &[geometry::HEAD_NOTATIONS, geometry::OPERATION_NOTATIONS];
pub use domain::MEMBER_FACTS_FROM;
mod functions;
mod interval;
mod operator_api;
mod standard;

use verin_kernel::{RegistrationError, RegistryBuilder};

/// Registers the standard sets, `Interval`, `Functions`, `derivative_of`
/// (the head of a partial derivative of a function), and the
/// domain-facts and application-facts hooks.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    standard::register(builder)?;
    interval::register(builder)?;
    functions::register(builder)?;
    derivative_of::register(builder)?;
    finite::register(builder)?;
    builder.static_notations(geometry::HEAD_NOTATIONS)?;
    builder.domain_facts(domain::facts)?;
    builder.application_facts(functions::application_facts)
}

/// Registers the operations declared for this area in the public API.
pub fn register_operations(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    operator_api::register(builder)?;
    builder.static_notations(geometry::OPERATION_NOTATIONS)?;
    algebra::register(builder)
}
