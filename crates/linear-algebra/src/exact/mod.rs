//! The dense exact cores: no expressions, only numbers. Each is a
//! verification candidate (see docs/design/architecture.md, "Verification-
//! friendly code").
//!
//! - [`integer`]: fraction-free Bareiss determinant over the integers;
//! - [`rational`]: Gauss-Jordan elimination over the rationals (reduced row
//!   echelon form, transform, inverse, null space, determinant);
//! - [`modular`]: elimination over `Z/pZ` (rank and determinant mod `p`);
//! - [`multimodular`]: integer determinant, rank and solve from many primes,
//!   in parallel;
//! - [`berkowitz`]: the division-free characteristic polynomial.

pub mod berkowitz;
pub mod integer;
pub mod modular;
pub mod multimodular;
pub mod rational;

pub(crate) mod finite_minimal;
mod residual;

pub(crate) mod integer_forms;
pub(crate) mod orthogonal;
pub(crate) mod triangular;
