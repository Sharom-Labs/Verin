//! The C API: `include/cedar.h` and the library behind it.
//!
//! A hand-written core (workspaces, contexts, errors, values, symbols and
//! numbers, arithmetic, serialized values, the generic entry point) plus one
//! typed function per declared operation, generated from the declarations
//! by `just generate` into `src/generated/` (with the header). Every typed
//! function calls the public Rust API (`cedar`), so C, Python, and Rust
//! share one implementation. See docs/design/c-api.md.
//!
//! The contract every exported function relies on is stated once in the
//! header: object pointers are null or live objects from Cedar, other
//! pointers are null or valid for their documented use, and a context is
//! used by one thread at a time (only `cedar_context_cancel` may come from
//! another). Within it, nothing a C program does can crash the process
//! through Cedar: null pointers, invalid UTF-8, wrong handles, and engine
//! panics all come back as error statuses.

include!("modules.rs");
