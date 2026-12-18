//! Verin's dev-only test runner.
//!
//! Builds the workspace's test binaries, runs each regular-tier test with
//! one test thread per worker process, and judges what it measured:
//!
//! - a regular-tier test whose calibrated median exceeds 1 ms fails (only
//!   tests over budget on their first run are repeated);
//! - instructions up beyond tolerance, or a lone slowdown with flat
//!   neighbors, is a regression; wall time up with flat instructions, or a
//!   mass slowdown, is contention (reported, never a failure);
//! - allocation counts and bytes, peak heap, and peak engine-accounted bytes
//!   are deterministic: growth beyond tolerance is a regression, and
//!   regular-tier tests have a ceiling; engine leaks fail the test.
//!
//! Writing tests for it:
//!
//! - start each test with `let test = verin_test_support::start();` (and
//!   `test.track_engine_memory(workspace.engine_memory())` once it has a
//!   workspace); without the guard only wall time is known;
//! - `#[ignore = "slow"]` (or `"slow: why"`) puts a test in the slow tier,
//!   run by `just test-slow`; any other ignore reason disables it (listed
//!   as skipped with its reason).
//!
//! Baselines are rolling medians per machine. The pure parts (statistics,
//! classification, baselines, selection, harness output parsing) are public
//! for tests.

pub mod aggregation;
pub mod baselines;
pub mod calibration;
pub mod cargo;
pub mod classification;
pub mod cli;
pub mod environment;
pub mod execution;
pub mod libtest;
pub mod measurement;
pub mod options;
pub mod report;
pub mod selection;
pub mod statistics;
