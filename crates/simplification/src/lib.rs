//! The simplify framework (see `docs/design/simplify.md`).
//!
//! - [`options`]: the selection of methods, the strategy, and the budget.
//! - [`methods`]: the registry of methods by family and dotted name; each
//!   method proposes local rewrites of one part, citing the theorems that
//!   prove them.
//! - [`measure`]: the size measure "simpler" means.
//! - [`engine`]: the passes (bottom-up sweeps until nothing shrinks) and the
//!   structurally terminating search strategies.
//! - [`report`]: the steps taken and whether the budget ran out, and their
//!   recording as a `rewrite_chain` certificate.

mod engine;
mod measure;
pub mod methods;
mod operation;
pub mod options;
mod report;
mod rewrite;

use verin_kernel::{Error, ErrorKind, RegistrationError, RegistryBuilder};

pub use engine::simplify_with_report;
pub use measure::size;
pub use options::{Options, Strategy};
pub use report::{Report, SimplifyStep};

/// The operations [`register`] adds, for registries built from a subset of
/// crates (tests): pass them to `RegistryBuilder::finish`.
pub const OPERATIONS: &[&str] = &["simplify", "simplify.report"];

pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation_with_cache_filter(
        "simplify",
        operation::simplify_operation,
        operation::deterministic,
    )?;
    verin_kernel::register_incomplete_best(
        builder,
        "simplify",
        "call again with a larger limit to continue simplifying",
    )?;
    builder.operation("simplify.report", operation::report_operation)
}

pub(crate) fn invalid(parameter: &str, message: impl Into<String>) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}
