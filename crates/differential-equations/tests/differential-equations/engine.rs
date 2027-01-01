//! The engine as these tests see it: the API the `verin` crate re-exports,
//! and a registry of only the areas the tests use (core-functions, elementary-functions, sets, conditions, algebra, algebraic-numbers, linear-algebra, calculus, incomplete, integration, solving, rewriting, simplification, printing, parsing, checking).
//! Not the `verin` crate itself, which links every area: an edit to an
//! area not listed here does not rebuild these tests.

use std::sync::{Arc, OnceLock};

pub use verin_api::*;
pub use verin_execution::Run;
pub use verin_kernel::*;

type Registration = fn(&mut RegistryBuilder) -> Result<(), RegistrationError>;

const AREAS: &[Registration] = &[
    verin_core_functions::register,
    verin_elementary_functions::register,
    verin_sets::register,
    verin_conditions::register,
    verin_algebra::register,
    verin_algebraic_numbers::register,
    verin_linear_algebra::register,
    verin_calculus::register,
    verin_incomplete::register,
    verin_integration::register,
    verin_solving::register,
    verin_rewriting::register,
    verin_simplification::register,
    verin_printing::register,
    verin_parsing::register,
    verin_checking::register,
];

// This fixed subset does not register the sets API operations.
const STATIC_AREAS: &[&[StaticNotations]] = &[
    verin_elementary_functions::STATIC_NOTATIONS,
    verin_sets::STATIC_HEAD_NOTATIONS,
    verin_linear_algebra::STATIC_NOTATIONS,
    verin_calculus::STATIC_NOTATIONS,
];
const STATIC_ROWS: usize = static_row_count(STATIC_AREAS);
static STATIC_INDEX: StaticCatalogueIndex<STATIC_ROWS, { (4 * STATIC_ROWS).next_power_of_two() }> =
    StaticCatalogueIndex::new(STATIC_AREAS);

fn builder() -> RegistryBuilder {
    let mut builder = RegistryBuilder::new();
    for register in AREAS {
        register(&mut builder).unwrap();
    }
    for operation in verin_api::cacheable_operations() {
        builder.cacheable_if_registered(operation);
    }
    builder
}

/// Cached: generated operation handles remember the registry they last
/// resolved against, so the tests share one.
pub fn registry() -> Arc<Registry> {
    static REGISTRY: OnceLock<Arc<Registry>> = OnceLock::new();
    REGISTRY
        .get_or_init(|| Arc::new(builder().finish_prevalidated(&STATIC_INDEX).unwrap()))
        .clone()
}

#[test]
fn the_fixed_registry_matches_its_declarations() {
    let _test = verin_test_support::start();
    let builder = builder();
    builder.validate_static_index(&STATIC_INDEX).unwrap();
    let operations = [
        verin_elementary_functions::OPERATIONS,
        verin_conditions::OPERATIONS,
        verin_algebra::OPERATIONS,
        verin_algebraic_numbers::OPERATIONS,
        verin_linear_algebra::OPERATIONS,
        verin_calculus::OPERATIONS,
        verin_integration::OPERATIONS,
        verin_solving::OPERATIONS,
        verin_rewriting::OPERATION_NAMES,
        verin_simplification::OPERATIONS,
        verin_printing::OPERATIONS,
        verin_parsing::OPERATIONS,
    ]
    .concat();
    assert!(builder.finish(&operations).is_ok());
}
