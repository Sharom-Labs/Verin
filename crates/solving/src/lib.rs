//! `solve`: equations solved into a `Solution` value, certified by
//! substituting the solutions back.
//!
//! A solution is `solution(equations, unknowns, cases)` (see
//! docs/design/solving.md): cases with conditions on the parameters that
//! cover every value without overlap, each holding a solution set
//! (`FiniteSet`, `ImageSet` families over free unknowns or introduced
//! integers, `Union`s of them). A region no method handles holds the
//! unevaluated `solve(equations, unknowns)`, so the solution is not
//! complete; nothing raises for it.
//!
//! Methods: linear systems by Gauss–Jordan elimination with case splits
//! on the pivots, one polynomial in one unknown (exact roots; formulas up
//! to degree 2 over parameters), polynomial systems through lexicographic
//! Gröbner bases, elimination by substitution, and inverse functions for
//! one occurrence of `exp`, `log`, `sin`, `cos`, or `tan`.

mod build;
mod cases;
mod certificates;
mod domain;
mod elimination;
mod equations;
mod function;
mod groebner;
mod inverse;
mod linear;
mod operation;
mod polynomial;
mod products;
mod rational;
mod univariate;
mod value;
mod when;

use cedar_kernel::{Error, ErrorKind, RegistrationError, RegistryBuilder};

pub use function::{SOLUTION, UNSOLVED};

/// The operations [`register`] adds, for registries built from a subset of
/// crates (tests): pass them to `RegistryBuilder::finish`.
pub const OPERATIONS: &[&str] = &["solve", "when"];

/// Registers `solve`, `when`, and the functions `solution` and `solve` (the
/// unevaluated solution set).
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    function::register(builder)?;
    builder.operation("solve", operation::solve_operation)?;
    builder.operation("when", when::when_operation)
}

pub(crate) fn invalid(parameter: &str, message: impl Into<String>) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}

pub(crate) fn internal(message: &str) -> Error {
    Error::new(ErrorKind::Internal, message)
}
