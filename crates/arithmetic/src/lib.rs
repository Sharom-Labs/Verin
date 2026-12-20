//! Integers, rationals, core ball arithmetic, and correctly rounded Float
//! basics.
//!
//! An Aeneas verification target: code here is plain monomorphic Rust with
//! simple loops in the default build. Expensive operations take a
//! [`Run`](verin_execution::Run) so they can be cancelled. The optional
//! dynamically linked GMP backend is outside the extracted model.
//!
//! Number theory lives in `verin-number-theory`; each function's
//! guaranteed-precision algorithms live in the crate that owns the function.

mod ball;
mod dyadic;
mod error;
mod float;
mod integer;
mod magnitude;
mod rational;
mod rational_batch;

pub use ball::Ball;
pub use dyadic::{Dyadic, Rounding};
pub use error::ArithmeticError;
pub use float::Float;
pub use integer::owned::ExactDivisor;
pub use integer::{Integer, ParseIntegerError};
pub use rational::Rational;
