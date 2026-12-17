//! Storage contract tests: public behavior only. Modules mirror the
//! crate's `src/`. Tests that touch the filesystem are in the slow tier
//! (they create a temporary directory).

mod support;

mod cache;
mod disk;
mod identity;
mod save;
mod workspace;
