//! Integers, rationals, core ball arithmetic, and correctly rounded Float
//! basics.
//!
//! An Aeneas verification target: code here is plain monomorphic Rust with
//! simple loops, no outside crates, and no `unsafe`. Expensive operations take
//! a [`Run`](cedar_execution::Run) so they can be cancelled.
//!
//! Number theory lives in `cedar-number-theory`; each function's
//! guaranteed-precision algorithms live in the crate that owns the function.

mod error;
mod integer;
mod magnitude;
mod rational;

pub use error::ArithmeticError;
pub use integer::{Integer, ParseIntegerError};
pub use rational::Rational;
