//! Cancellation, progress, time and memory limits, checkpoints, and parallel
//! maps with identical results on any number of threads.
//!
//! Everything long-running in Verin receives a [`Run`] and calls
//! [`Run::check`] at regular points. That is where cancellation, time limits,
//! and memory limits take effect, so no computation can hang a session.
//!
//! This crate knows nothing about expressions or settings.

mod clock;
mod digest;
mod interrupt;
mod limits;
mod memory;
mod parallel;
mod process_memory;
mod run;
mod stack;

pub use stack::*;

pub use clock::{Clock, FakeClock};
pub use digest::Sha256;
pub use interrupt::{Interrupt, InterruptKind};
pub use limits::Limits;
pub use memory::EngineMemory;
pub use parallel::{ThreadBudget, first_in_order, map_in_order};
pub use process_memory::process_resident_memory;
pub use run::{CancelToken, DEFAULT_THREADS, Run};
