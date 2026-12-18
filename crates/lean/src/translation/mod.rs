//! The expression-to-Lean boundary used by certificate replay.

#[allow(
    clippy::manual_map,
    reason = "Keep Option control flow explicit in the Aeneas extraction"
)]
mod core;
pub use core::*;

mod print;
pub use print::{Atom, each, print};
