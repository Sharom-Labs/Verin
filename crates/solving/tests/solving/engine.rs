//! The engine as these tests see it: the API the `cedar` crate re-exports,
//! and a registry of only the areas the tests use (core-functions, elementary-functions, sets, conditions, algebra, algebraic-numbers, linear-algebra, calculus, solving, rewriting, simplification, printing, parsing, checking).
//! Not the `cedar` crate itself, which links every area: an edit to an
//! area not listed here does not rebuild these tests.

use std::sync::{Arc, OnceLock};

pub use cedar_api::*;
pub use cedar_execution::Run;
pub use cedar_kernel::*;

type Registration = fn(&mut RegistryBuilder) -> Result<(), RegistrationError>;

const AREAS: &[Registration] = &[
    cedar_core_functions::register,
    cedar_elementary_functions::register,
    cedar_sets::register,
    cedar_conditions::register,
    cedar_algebra::register,
    cedar_algebraic_numbers::register,
    cedar_linear_algebra::register,
    cedar_calculus::register,
    cedar_solving::register,
    cedar_rewriting::register,
    cedar_simplification::register,
    cedar_printing::register,
    cedar_parsing::register,
    cedar_checking::register,
];

/// Cached: generated operation handles remember the registry they last
/// resolved against, so the tests share one.
pub fn registry() -> Arc<Registry> {
    static REGISTRY: OnceLock<Arc<Registry>> = OnceLock::new();
    REGISTRY
        .get_or_init(|| {
            let mut builder = RegistryBuilder::new();
            for register in AREAS {
                register(&mut builder).unwrap();
            }
            let operations: Vec<&str> = [
                cedar_elementary_functions::OPERATIONS,
                cedar_conditions::OPERATIONS,
                cedar_algebra::OPERATIONS,
                cedar_algebraic_numbers::OPERATIONS,
                cedar_linear_algebra::OPERATIONS,
                cedar_calculus::OPERATIONS,
                cedar_solving::OPERATIONS,
                cedar_rewriting::OPERATION_NAMES,
                &["simplify"],
                &["to_text"],
                &["parse"],
            ]
            .concat();
            for operation in cedar_api::cacheable_operations() {
                if operations.contains(&operation) {
                    builder.cacheable(operation);
                }
            }
            Arc::new(builder.finish(&operations).unwrap())
        })
        .clone()
}
