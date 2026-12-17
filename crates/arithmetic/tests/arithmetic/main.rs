//! Arithmetic contract tests: public behavior only. One test binary; modules
//! mirror the crate's `src/` tree. Property tests use the seeded generator in
//! `support` with modest case counts; the larger sweeps are `#[ignore]`d.

mod reference;
mod support;

mod dyadic;
mod error;
mod integer;
mod rational;
