//! Execution contract tests: public behavior only. One test binary; modules
//! mirror the crate's `src/` tree. Nothing here sleeps: time-limit tests use
//! the fake clock.

mod support;

mod clock;
mod digest;
mod interrupt;
mod memory;
mod parallel;
mod process_memory;
mod run;
