//! The declarations, one file per owning area. Each file exports
//! `OPERATIONS`; [`crate::operations`] lists them all.

pub mod algebra;
pub mod algebraic_numbers;
pub mod calculus;
pub mod conditions;
pub mod elementary_functions;
pub mod integration;
pub mod linear_algebra;
pub mod number_theory;

pub mod numeric;
pub mod parsing;
pub mod printing;
pub mod rewriting;
pub mod sets;
pub mod simplification;
pub mod solving;
pub mod special_functions;
pub mod units;
