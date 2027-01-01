//! Contract tests of exact decisions about polynomial inequalities. Expected
//! values are derived by hand or checked with an independent system; every
//! certificate is checked again here. One test binary; modules follow the
//! questions the crate answers.

mod engine;
mod line;
mod random;
mod support;

// Installs the counting allocator the test runner reads.
use verin_test_support as _;

mod agreement;
mod certificates;
mod elimination;
mod existence;
mod linear;
mod optimum;
mod reading;
