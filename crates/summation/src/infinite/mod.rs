//! Infinite sums: whether they converge, and their values.
//!
//! - [`growth`]: how the terms of a product or sum behave, exactly;
//! - [`convergence`]: tests that decide, for hypergeometric terms, and a
//!   comparison for sums with harmonic numbers and the like;
//! - [`leading_term`]: the same for nested sums, and when they diverge;
//! - [`rational`]: rational summands, by polygamma functions at every root
//!   of the denominator;
//! - [`hypergeometric`]: the classical theorems with their conditions;
//! - [`shift_certificate`]: a check of those theorems by telescoping;
//! - [`value_chain`]: those theorems derived from one another, with the limits;
//! - [`telescoped`]: the limit of a telescoper.

pub mod convergence;
pub mod growth;
pub mod hypergeometric;
pub mod leading_term;
pub mod rational;
pub mod shift_certificate;
pub mod telescoped;
mod theorems;
pub mod value_chain;
