//! The engine-free part of Cedar's real-workload benchmark harness
//! (`just bench`).
//!
//! Workloads are defined as data in `benchmarks/` at the repository root
//! (provenance, expected result, stored reference numbers; format
//! version 1) and as Rust programs in `cedar-benchmarks`, keyed by the same
//! id. The runner starts the programs' binary as child processes, each of
//! which measures exactly one region per run (the CAS work) with hardware
//! instruction counters, and reads their samples.
//!
//! The runner reuses `cedar-test-runner` for statistics, per-machine
//! baselines, calibration, contention, and the regression rules.

pub mod compare;
pub mod data;
pub mod definitions;
pub mod measurement;
pub mod options;
pub mod runner;
