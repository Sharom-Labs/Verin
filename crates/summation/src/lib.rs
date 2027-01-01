//! Linear recurrences, summation in difference fields, and infinite sums
//! and products.
//!
//! Nothing here is public: there is no operation, no declaration, and no
//! text for users, and the `verin` crate does not link this one. The
//! modules are `pub` for the tests and for `verin-discrete`, which owns
//! `sum` and `product` and will call them. The interface questions are
//! collected, undecided, in docs/design/recurrences-and-summation.md.
//!
//! Every answer comes with data that a separate, much simpler function
//! checks: a sequence is put into its recurrence, a telescoping identity is
//! expanded, a partial fraction is added up again. The search is never
//! repeated by the check, and nothing unchecked is returned.
//!
//! The work is counted (see [`field::WORK`]). [`sums`], [`q_series`], and
//! [`recurrence::initial_values::solve`] say where it is used up; the parts
//! below them return an error, for which [`field::is_work_limit`] asks.
//!
//! Layers, from the bottom:
//!
//! - [`field`], [`polynomial`], [`linear_algebra`]: exact algebra over the
//!   constants, the same as in `verin-differential-equations`;
//! - [`shift`], [`sequence`]: the shift on rational functions, and sums of
//!   hypergeometric terms with exact values;
//! - [`recurrence`]: linear recurrences with polynomial coefficients;
//! - [`difference_field`]: indefinite sums with nested sums and products;
//! - [`infinite`]: convergence and values of infinite sums;
//! - [`product`]: finite and infinite products of rational functions;
//! - [`q_series`]: telescoping for terms in `qᵏ`;
//! - [`reading`], [`writing`]: between expressions and that data;
//! - [`validity`]: for which parameters an answer holds;
//! - [`sums`]: sums of expressions, by all of this.

#![doc(hidden)]

pub mod build;
pub mod difference_field;
pub mod field;
pub mod infinite;
pub mod linear_algebra;
pub mod polynomial;
pub mod product;
pub mod q_series;
pub mod reading;
pub mod recurrence;
pub mod sequence;
pub mod shift;
pub mod sums;
pub mod validity;
pub mod writing;

use std::fmt;

use verin_kernel::{Error, ErrorKind};

/// Why an answer may leave something out.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    /// A polynomial would have a higher degree than is solved for.
    Degree,
    /// The recurrence has a higher order than is treated.
    Order,
    /// Too many pairs of factors to try.
    Candidates,
    /// A coefficient has factors whose roots are not in the field of
    /// constants: solutions that need them separately are not looked for.
    Factors,
    /// Too many initial values to compute one by one.
    Window,
    /// The answer holds for generic parameters; a special value can have
    /// more.
    Parameters,
    /// The work for one problem was used up.
    Work,
}

impl fmt::Display for Limit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Limit::Degree => "the degree of a possible solution is above the limit",
            Limit::Order => "the order of the recurrence is above the limit",
            Limit::Candidates => "the coefficients have too many factors to try all pairs",
            Limit::Factors => {
                "a coefficient has irrational roots, and solutions that separate them were not tried"
            }
            Limit::Window => "a singular index is too far from the first one",
            Limit::Work => "the work limit was reached",
            Limit::Parameters => "special values of the parameters can have further solutions",
        })
    }
}

pub(crate) fn internal(message: &str) -> Error {
    Error::new(ErrorKind::Internal, message)
}

pub(crate) fn invalid(parameter: &str, message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}

pub(crate) fn polynomial_error(error: verin_polynomials::PolynomialError) -> Error {
    match error {
        verin_polynomials::PolynomialError::Interrupted(interrupt) => interrupt.into(),
        other => Error::new(ErrorKind::Internal, other.to_string()),
    }
}
