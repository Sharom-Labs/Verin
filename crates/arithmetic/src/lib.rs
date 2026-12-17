//! Integers, rationals, core ball arithmetic, and correctly rounded Float
//! basics.
//!
//! An Aeneas verification target: code here is plain monomorphic Rust with
//! simple loops, no outside crates, and no `unsafe`. Expensive operations take
//! a [`Run`](cedar_execution::Run) so they can be cancelled.
//!
//! Number theory lives in `cedar-number-theory`; each function's
//! guaranteed-precision algorithms live in the crate that owns the function.

mod ball;
mod dyadic;
mod error;
mod float;
mod integer;
mod magnitude;
mod rational;
mod rounding;

pub use ball::Ball;
pub use dyadic::Dyadic;
pub use error::ArithmeticError;
pub use float::Float;
pub use integer::{Integer, ParseIntegerError};
pub use rational::Rational;
pub use rounding::Rounding;
