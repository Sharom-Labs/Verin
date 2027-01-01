//! The `root_counts` checker of `root_of`, `all_roots`, and `real_roots`.
//!
//! Independent of the root search: the polynomial is read again from the
//! input, each result value is evaluated to a guaranteed box (root values
//! through their constant enclosures, radicals through box arithmetic), and
//! exact counts around the boxes check the whole claim: the values, their
//! multiplicities and order, and that none is missing, or the index (see
//! `counts`). A count that differs refutes the result. Level:
//! `numerically_checked` (the boxes are guaranteed, but a value inside an
//! isolating box is shown equal to the root only up to the box's width).

use verin_kernel::{Error, ErrorKind, Expr};

use super::Checks;

mod certificate;
mod complex;
mod counts;
pub mod irreducible;
pub mod minimal;
pub mod quotient;
pub(crate) mod reading;
mod real;
pub mod ties;
mod tower;
mod trig_relation;
pub mod witness;
pub(crate) mod zero;

pub(crate) use certificate::{check_isolation_payload, indexed_layout, isolation_replay_ready};

/// The checker's name, as the declarations spell it.
pub const ROOT_COUNTS: &str = "root_counts";
/// The certificate kind recorded by the operations (payload `[p, roots...]`).
pub const ROOT_ISOLATION: &str = "root_isolation";

pub(crate) const CHECKS: Checks = Checks {
    verified: false,
    operations: &[
        ("all_roots", ROOT_COUNTS, Some(counts::check_all_roots)),
        ("real_roots", ROOT_COUNTS, Some(counts::check_real_roots)),
        ("root_of", ROOT_COUNTS, Some(counts::check_root_of)),
    ],
    certificates: &[(
        ROOT_ISOLATION,
        Some(|ctx, c| check_isolation_payload(ctx, &c.payload)),
    )],
};

/// `claim`: the result value found wrong.
fn refuted(claim: Expr, what: &str) -> Error {
    Error::new(
        ErrorKind::ClaimRefuted {
            claim,
            counterexample: None,
        },
        format!("root_counts: {what}"),
    )
}

pub(super) fn internal(error: verin_polynomials::PolynomialError) -> Error {
    match error {
        verin_polynomials::PolynomialError::Interrupted(i) => i.into(),
        other => Error::new(ErrorKind::Internal, other.to_string()),
    }
}
