//! Cylindrical algebraic decomposition.
//!
//! Collins, "Quantifier elimination for real closed fields by cylindrical
//! algebraic decomposition" (1975), with Lazard's projection ("An improved
//! projection for cylindrical algebraic decomposition", 1994) and lifting,
//! whose validity in every dimension and without a condition on the input is
//! Theorem 5.1 of McCallum, Parusinski, and Paunescu, "Validity proof of
//! Lazard's method for CAD construction", Journal of Symbolic Computation 92
//! (2019). Cells are visited depth first, and a stack is left as soon as the
//! truth of the formula is settled (Collins and Hong, "Partial cylindrical
//! algebraic decomposition for quantifier elimination", 1991).

mod description;
mod fiber;
mod lifting;
mod projection;

pub(crate) use description::describe;
pub(crate) use fiber::solve_fiber;
pub(crate) use lifting::{Decomposition, FreeCell, Place};
pub(crate) use projection::Projection;

/// How a variable that isn't free is bound.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Quantifier {
    /// For some real value.
    Exists,
    /// For every real value.
    ForAll,
}
