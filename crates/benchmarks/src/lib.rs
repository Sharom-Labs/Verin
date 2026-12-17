//! Cedar's real-workload benchmark harness (`just bench`).
//!
//! Workloads are defined as data in `benchmarks/` at the repository root
//! (provenance, expected result, stored reference numbers; format
//! version 1) and as Rust programs in [`programs`], keyed by the same id. Each run
//! of a program builds a fresh workspace, does its setup, and measures
//! exactly one region (the CAS work) with hardware instruction counters.
//!
//! The runner reuses `cedar-test-runner` for statistics, per-machine
//! baselines, calibration, contention, and the regression rules, and
//! `cedar-test-counters` for the counters themselves.

pub mod child;
pub mod cli;
pub mod compare;
pub mod data;
pub mod definitions;
pub mod measurement;
pub mod options;
pub mod programs;
pub mod runner;
pub mod session;
pub mod srepr;
