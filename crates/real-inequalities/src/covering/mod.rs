//! Satisfiability by cylindrical algebraic coverings.
//!
//! Ábrahám, Davenport, England, and Kremer, "Deciding the consistency of
//! non-linear real arithmetic constraints with a conflict driven search using
//! cylindrical algebraic coverings", Journal of Logical and Algebraic Methods
//! in Programming 119 (2021). Values are chosen one variable at a time. Where
//! the formula fails, the failure is widened to an interval around the value;
//! when intervals cover the whole line, a failure for the value before is
//! read off. The generalization to one cell is that of Brown and Kosta,
//! "Constructing a single cell in cylindrical algebraic decomposition" (2015).
//!
//! Unlike a decomposition, a refutation leaves a short record: the sample
//! points of the covering. [`CoveringNode`] can be replayed without search.
//!
//! The cells rest on McCallum's theorem ("An improved projection operation for
//! cylindrical algebraic decomposition", 1998, Theorem 2), which wants no
//! polynomial to vanish identically over the cell below. Where that happens
//! the method stops with [`Limit::VanishingPolynomial`](crate::Limit). It also
//! wants the discriminant to have constant order on that cell, not only
//! constant sign; `characterization` says why that is so here.

mod cell;
mod characterization;
mod cover;
mod search;

pub use search::CoveringNode;
pub(crate) use search::{CoveringAnswer, replay, search};
