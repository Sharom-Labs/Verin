//! Algorithms for ordinary differential equations.
//!
//! Nothing here is public: there is no operation, no declaration, and no
//! text for users, and the `verin` crate does not link this one. The
//! modules are `pub` for the tests and for the area that will call them.
//! The interface questions are collected, undecided, in
//! docs/design/ordinary-differential-equations.md.
//!
//! An [`Equation`](problem::Equation) is an expression in `x` and symbols
//! for `y, y', …`; an [`Answer`](problem::Answer) is a list of families of
//! solutions, each with its constants and the conditions under which it
//! holds, and says whether others may exist. Every family passes one check,
//! [`check::verify`]: put into the equation, it gives an identity under
//! those conditions.
//!
//! Layers, from the bottom:
//!
//! - [`field`], [`polynomial`], [`linear_algebra`]: exact algebra over the
//!   constants of an equation;
//! - [`operator`], [`kovacic`], [`third_order`], [`rational_system`],
//!   [`constant_system`], [`formal`], [`special`]: linear equations as data,
//!   no expressions;
//! - [`build`], [`reading`], [`check`]: between expressions and that data;
//! - [`first_order`], [`higher_order`], [`linear`], [`system`],
//!   [`variable_system`], [`series`]: the methods;
//! - [`initial_data`]: initial and boundary values, a step of its own;
//! - [`real_line`]: statements without a solution: existence, uniqueness,
//!   long-time behavior, and the eigenvalues of regular problems.

#![doc(hidden)]

pub mod build;
pub mod check;
pub mod constant_system;
pub mod field;
pub mod first_order;
pub mod formal;
pub mod higher_order;
pub mod initial_data;
pub mod kovacic;
pub mod linear;
pub mod linear_algebra;
pub mod operator;
pub mod polynomial;
pub mod problem;
pub mod rational_system;
pub mod reading;
pub mod real_line;
pub mod series;
pub mod services;
pub mod special;
pub mod system;
pub mod third_order;
pub mod variable_system;

mod pieces;
mod solve;
mod width;

pub use problem::{Answer, Equation, Family};
pub use services::{EngineServices, Services};
pub use solve::solve;

use verin_kernel::{Error, ErrorKind};

pub(crate) fn internal(message: &str) -> Error {
    Error::new(ErrorKind::Internal, message)
}

/// Whether `error` says that no value exists, rather than that something
/// went wrong or was interrupted.
pub(crate) fn is_undefined(error: &Error) -> bool {
    matches!(error.kind, ErrorKind::Undefined { .. })
}

/// Whether `error` only says that a method does not apply: everything but
/// an interruption and a fault of a program.
pub(crate) fn is_recoverable(error: &Error) -> bool {
    !matches!(
        error.kind,
        ErrorKind::Interrupted { .. } | ErrorKind::Internal
    )
}

pub(crate) fn polynomial_error(error: verin_polynomials::PolynomialError) -> Error {
    match error {
        verin_polynomials::PolynomialError::Interrupted(interrupt) => interrupt.into(),
        other => Error::new(ErrorKind::Internal, other.to_string()),
    }
}
