//! The C API: `include/verin.h` and the library behind it.
//!
//! A hand-written core (workspaces, contexts, errors, values, symbols and
//! numbers, arithmetic, serialized values, the generic entry point) plus one
//! typed function per declared operation, generated from the declarations
//! by `just generate` into `src/generated/` (with the header). Every typed
//! function calls the public Rust API (`verin`), so C, Python, and Rust
//! share one implementation. See docs/design/c-api.md.
//!
//! The contract every exported function relies on is stated once in the
//! header: object pointers are null or live objects from Verin, other
//! pointers are null or valid for their documented use, and a context is
//! used by one thread at a time (only `verin_context_cancel` may come from
//! another). Within it, nothing a C program does can crash the process
//! through Verin: null pointers, invalid UTF-8, wrong handles, and engine
//! panics all come back as error statuses.

#[allow(unsafe_code)]
mod budget;
pub use budget::CallBudget;
#[allow(unsafe_code)]
mod calls;
mod context;
mod errors;
#[allow(unsafe_code)]
mod exports;
// Generated code is not reformatted, and spells out every conversion.
#[rustfmt::skip]
#[allow(unsafe_code, non_camel_case_types, clippy::all)]
mod generated;
mod live;
mod operations;
mod panics;
#[allow(unsafe_code)]
mod raw;
mod status;
mod values;

pub use context::{Context, WorkspaceHandle, call};
pub use errors::ErrorRecord;
pub use exports::*;
pub use generated::*;
pub use raw::NUL_TERMINATED;
pub use status::*;

pub(crate) use verin::{Budget, Cost, CustomMethod};
