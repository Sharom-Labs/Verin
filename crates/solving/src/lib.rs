//! `solve`: equations solved into a `Solution` value, certified by
//! substituting the solutions back.
//!
//! A solution is `solution(equations, unknowns, cases)` (see
//! docs/design/solving.md): cases with conditions on the parameters that
//! cover every value without overlap, each holding a solution set
//! (`FiniteSet`, `ImageSet` families over free unknowns or introduced
//! integers, `union`s of them). A region no method handles holds the
//! unevaluated `solve(equations, unknowns)`, so the solution is not
//! complete; nothing raises for it.
//!
//! Methods: linear systems by Gauss–Jordan elimination with case splits
//! on the pivots, one polynomial in one unknown (exact roots; formulas up
//! to degree 2 over parameters), polynomial systems through lexicographic
//! Gröbner bases, elimination by substitution, and inverse functions for
//! one occurrence of `exp`, `log`, `sin`, `cos`, or `tan`.

mod blocks;
mod build;
mod cases;
mod certificates;
mod curve;
mod diophantine;
mod domain;
mod elimination;
mod equations;
mod exponential;
mod function;
mod groebner;
mod inequalities;
mod integer_window;
mod inverse;
mod lambert;
mod linear;
mod logarithms;
mod magnitude;
mod operation;
mod piecewise;
mod polynomial;
mod products;
mod radical;
mod rational;
mod reading;
mod request;
mod resultant;
mod same_trig;
mod separable;
mod univariate;
mod value;
mod vector;
mod when;

use verin_kernel::{Error, ErrorKind, RegistrationError, RegistryBuilder};

pub use function::{SOLUTION, UNSOLVED};

/// The operations [`register`] adds, for registries built from a subset of
/// crates (tests): pass them to `RegistryBuilder::finish`.
pub const OPERATIONS: &[&str] = &[
    "solve",
    "explicit",
    "when",
    "solution_cases",
    "solution_values",
    "solution_unknowns",
    "solution_set",
    "solution_is_finite",
    "solution_free_unknowns",
    "solution_introduced_symbols",
    "solution_general",
    "solution_definedness",
];

/// Registers `solve`, `when`, and the functions `solution` and `solve` (the
/// unevaluated solution set).
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    function::register(builder)?;
    builder.operation("solve", operation::solve_operation)?;
    builder.operation("explicit", reading::explicit_operation)?;
    builder.operation("when", when::when_operation)?;
    builder.operation("solution_cases", reading::cases_operation)?;
    builder.operation("solution_values", reading::values_operation)?;
    builder.operation("solution_unknowns", reading::unknowns_operation)?;
    builder.operation("solution_set", reading::set_operation)?;
    builder.operation("solution_is_finite", reading::is_finite_operation)?;
    builder.operation("solution_free_unknowns", reading::free_unknowns_operation)?;
    builder.operation(
        "solution_introduced_symbols",
        reading::introduced_symbols_operation,
    )?;
    builder.operation("solution_general", reading::general_operation)?;
    builder.operation("solution_definedness", reading::definedness_operation)?;
    Ok(())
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
