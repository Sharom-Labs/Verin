//! The C surface: not generated yet.
//!
//! Planned outputs, from the same declarations (see the "Rust and C surface"
//! design): per area, a header section and `extern "C"` functions in
//! `cedar-c`, each `cedar_<identifier>(ctx, arguments..., &options, &result)`
//! returning a status code, with `cedar_<identifier>_options_init` for every
//! options struct and `cedar_<identifier>_lazy` for every lazy form; plus the
//! generic `cedar_operation_call` that other languages can wrap from the
//! declarations. Outputs would go under `crates/c/src/generated/` and
//! `crates/c/include/`, one file per area like the Rust and Python layers.

use cedar_declarations::{Area, Operation};

use crate::OutputFile;

pub fn outputs(_areas: &[(Area, Vec<&Operation>)]) -> Vec<OutputFile> {
    Vec::new()
}
