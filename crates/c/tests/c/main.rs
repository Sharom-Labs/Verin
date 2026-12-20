//! Contract tests for the C API, calling the exported functions exactly as
//! a C program does (and, in `program`, from a real C program). Modules
//! mirror `src/`; `support` opens a workspace and a context per test.

// Tests call the `unsafe extern "C"` functions with pointers to locals,
// which is the whole point; a `SAFETY:` comment on each call would only
// repeat that.
#![allow(unsafe_code, clippy::undocumented_unsafe_blocks)]

mod support;

mod context;
mod exports;
mod generated;
mod header;
mod integration;

mod program;
