//! Contract tests for the `verin` crate: the registry builds, every declared
//! operation is implemented exactly once, and the end-to-end slice works
//! through the public Rust API.

mod definedness;
mod evaluation;
mod extended_domains;
mod hash_collisions;
mod known_answers;
mod limits;
mod lost_conditions;
mod numbers;
mod printing;

#[rustfmt::skip]
mod reachability;
mod registry;
mod slice;
mod support;
mod vectors;
