//! Verin's real-workload benchmark programs and the `just bench` command.
//!
//! Each workload defined in `benchmarks/` at the repository root has a Rust
//! program in [`programs`], keyed by the same id. Each run of a program
//! builds a fresh workspace, does its setup, and measures exactly one
//! region (the CAS work) with hardware instruction counters ([`session`]).
//! Everything that does not need the engine (definitions, the runner,
//! measurement, comparison) is in `verin-benchmark-harness`, so an engine
//! edit rebuilds only this crate.

pub mod antiderivative;
pub mod child;
pub mod cli;
pub mod numeric_witness;
pub mod programs;
pub mod session;
pub mod srepr;
