//! Verin: links every area, runs their registrations, and re-exports the
//! public Rust API (the kernel's types, the execution types a host needs to
//! build a [`Run`], and the generated typed methods from `verin-api`).
//!
//! ```
//! use std::sync::Arc;
//!
//! use verin::*;
//!
//! let workspace = Workspace::new(verin::registry());
//! let run = Run::unlimited();
//! workspace.run(Arc::new(Settings::default()), &run, |ctx| {
//!     let x = ctx.symbol("x", SymbolOptions::default())?;
//!     ctx.simplify(x, SimplifyOptions::default())
//! })?;
//! # Ok::<(), Error>(())
//! ```

use std::sync::{Arc, OnceLock};

pub use verin_api::{Budget, IncompletePart, *};
#[doc(hidden)]
pub use verin_elementary_functions::is_imaginary_unit;
pub use verin_execution::{
    CancelToken, Clock, EngineMemory, Interrupt, InterruptKind, Limits, Run,
};
pub use verin_kernel::*;
#[doc(hidden)]
pub use verin_numeric::{
    APPROXIMATION, Arithmetic, COMPLEX_INTERVAL, FLOAT, float_ratio, rounded_binary,
};
#[doc(hidden)]
pub use verin_rewriting::binder;

/// Shared operator dispatch for C and Python. Inspect shape before forcing
/// either operand: otherwise a pending inverse cannot turn into a solve.
#[doc(hidden)]
pub fn matrix_binary(
    ctx: &Ctx<'_>,
    operation: Arithmetic,
    a: Expr,
    b: Expr,
) -> Result<Option<Expr>, Error> {
    if ctx.facts(a)?.domain.shape.is_some() || ctx.facts(b)?.domain.shape.is_some() {
        let value = match operation {
            Arithmetic::Multiply => ctx.matrix_multiply(a, b, Default::default())?,
            Arithmetic::Add => ctx.matrix_add(a, b, Default::default())?,
            Arithmetic::Subtract => ctx.matrix_add(
                a,
                ctx.matrix_multiply(ctx.integer(Integer::from_i64(-1))?, b, Default::default())?,
                Default::default(),
            )?,
            Arithmetic::Power => {
                let NodeView::Integer(n) = ctx.view(ctx.force_tree(b)?)? else {
                    return Err(Error::new(
                        ErrorKind::InvalidArgument {
                            parameter: "exponent".into(),
                        },
                        "use an integer matrix exponent",
                    ));
                };
                ctx.matrix_power(a, n, Default::default())?
            }
            Arithmetic::Divide => ctx.matrix_multiply(
                a,
                ctx.power(b, ctx.integer(Integer::from_i64(-1))?)?,
                Default::default(),
            )?,
        };
        return Ok(Some(value));
    }
    Ok(None)
}

/// The process registry: every crate's registrations, frozen once and
/// shared by every workspace.
///
/// Panics if a registration fails or a declared operation does not have
/// exactly one implementation: both are bugs in Verin, found by the first
/// test that builds the registry.
pub fn registry() -> Arc<Registry> {
    static REGISTRY: OnceLock<Arc<Registry>> = OnceLock::new();
    REGISTRY
        .get_or_init(|| match build_registry() {
            Ok(registry) => Arc::new(registry),
            Err(error) => panic!("the Verin registry failed to build: {error:?}"),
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
    for operation in verin_api::cacheable_operations() {
        builder.cacheable(operation);
    }
    let mut operations = verin_api::declared_operations();
    operations.extend([
        verin_api::BUDGETED_PENDING_OPERATION,
        verin_integration::ENDPOINT_DERIVATIVE,
        verin_integration::INTEGRAL_ATTEMPTS,
    ]);
    static NOTATIONS: StaticCatalogueStorage = StaticCatalogueStorage::new();
    builder.finish_with_static_catalogues(&operations, Some(&NOTATIONS))
}

type Registration = fn(&mut RegistryBuilder) -> Result<(), RegistrationError>;

/// Every crate's `register`, bottom up. Add a crate here when it starts
/// registering something.
const REGISTRATIONS: &[Registration] = &[
    verin_core_functions::register,
    verin_elementary_functions::register,
    verin_sets::register,
    verin_sets::register_operations,
    verin_units::register,
    verin_conditions::register,
    verin_algebra::register,
    verin_algebraic_numbers::register,
    verin_linear_algebra::register,
    verin_calculus::register,
    verin_solving::register,
    verin_integration::register,
    verin_rewriting::register,
    verin_api::register_incomplete_calls,
    verin_simplification::register,
    verin_printing::register_standard,
    verin_parsing::register,
    verin_numeric::register,
    verin_checking::register,
];
