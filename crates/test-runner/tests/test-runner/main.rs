//! Contract tests for `cedar-test-runner`'s public pieces; modules mirror
//! `src/`. Classification and baselines are pure functions over recorded
//! measurements, so fixtures here are plain numbers.

mod aggregation;
mod baselines;
mod cargo;
mod classification;
mod execution;
mod libtest;
mod measurement;
mod options;
mod report;
mod selection;
mod statistics;
