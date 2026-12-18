//! Cedar: links every area, runs their registrations, and re-exports the
//! public Rust API (the kernel's types, the execution types a host needs to
//! build a [`Run`], and the generated typed methods from `cedar-api`).
//!
//! ```
//! use std::sync::Arc;
//!
//! use cedar::*;
//!
//! let workspace = Workspace::new(cedar::registry());
//! let run = Run::unlimited();
//! workspace.run(Arc::new(Settings::default()), &run, |ctx| {
//!     let x = ctx.symbol("x", SymbolOptions::default())?;
//!     ctx.simplify(x, SimplifyOptions::default())
//! })?;
//! # Ok::<(), Error>(())
//! ```

use std::sync::{Arc, OnceLock};

pub use cedar_api::*;
pub use cedar_execution::{
    CancelToken, Clock, EngineMemory, Interrupt, InterruptKind, Limits, Run,
};
pub use cedar_kernel::*;

/// The process registry: every crate's registrations, frozen once and
/// shared by every workspace.
///
/// Panics if a registration fails or a declared operation does not have
/// exactly one implementation: both are bugs in Cedar, found by the first
/// test that builds the registry.
pub fn registry() -> Arc<Registry> {
    static REGISTRY: OnceLock<Arc<Registry>> = OnceLock::new();
    REGISTRY
        .get_or_init(|| match build_registry() {
            Ok(registry) => Arc::new(registry),
            Err(error) => panic!("the Cedar registry failed to build: {error:?}"),
        })
        .clone()
}

/// Builds a fresh registry (not cached). [`registry`] is the cached one;
/// this exists for tests of the registration itself.
pub fn build_registry() -> Result<Registry, RegistrationError> {
    let mut builder = RegistryBuilder::new();
    for register in REGISTRATIONS {
        register(&mut builder)?;
    }
    for operation in cedar_api::cacheable_operations() {
        builder.cacheable(operation);
    }
    builder.finish(&cedar_api::declared_operations())
}

type Registration = fn(&mut RegistryBuilder) -> Result<(), RegistrationError>;

/// Every crate's `register`, bottom up. Add a crate here when it starts
/// registering something.
const REGISTRATIONS: &[Registration] = &[
    cedar_core_functions::register,
    cedar_elementary_functions::register,
    cedar_sets::register,
    cedar_sets::register_operations,
    cedar_units::register,
    cedar_conditions::register,
    cedar_algebra::register,
    cedar_algebraic_numbers::register,
    cedar_linear_algebra::register,
    cedar_calculus::register,
    cedar_solving::register,
    cedar_integration::register,
    cedar_rewriting::register,
    cedar_simplification::register,
    cedar_printing::register,
    cedar_parsing::register,
    cedar_checking::register,
];
