//! Integrals of algebraic functions over ℚ by Trager's algorithm
//! (`verin_algebraic_functions`, docs/design/algebraic-integration.md):
//! reading the integrand, and writing the answer with its conditions.
//!
//! No method of `integrate` calls this yet.

mod reading;
mod writing;

use verin_algebraic_functions as functions;
use verin_kernel::{Ctx, Error, ErrorKind, Expr};

use crate::operation::{Integrator, Method};

pub use functions::{IncompleteReason, Limits, Obstruction};

/// What is known about the integral of an algebraic function.
#[derive(Clone, Debug)]
pub enum AlgebraicAnswer {
    /// An antiderivative with every condition it needs, confirmed by the
    /// independent derivative check.
    Elementary(Expr),
    /// A proof that no elementary integral exists.
    NotElementary(Obstruction),
    /// A limit on work or an unsupported curve: no statement.
    Incomplete(IncompleteReason),
    /// The integrand is not an algebraic function with coefficients in ℚ:
    /// it has a parameter, another constant, or another function.
    NotRead,
    /// An elementary integral exists, but the expression for it was not
    /// confirmed.
    Unconfirmed,
}

/// Integrates `integrand`, an expression in roots of algebraic functions
/// of `variable` over ℚ.
pub fn integrate_algebraic_function(
    ctx: &Ctx<'_>,
    integrand: Expr,
    variable: Expr,
    limits: &Limits,
) -> Result<AlgebraicAnswer, Error> {
    let k = functions::RationalField::new(ctx.run());
    let read = match reading::read(ctx, &k, variable, integrand, limits.field_degree)? {
        reading::Outcome::Read(read) => read,
        reading::Outcome::TooLarge(needed) => {
            return Ok(AlgebraicAnswer::Incomplete(IncompleteReason::FieldDegree {
                needed,
                limit: limits.field_degree,
            }));
        }
        reading::Outcome::NotAlgebraic => return Ok(AlgebraicAnswer::NotRead),
    };
    let found = match checked(functions::integrate(k, &read.integrand, limits))? {
        functions::Integral::Elementary(found) => found,
        functions::Integral::NotElementary(obstruction) => {
            return Ok(AlgebraicAnswer::NotElementary(obstruction));
        }
        functions::Integral::Incomplete(reason) => {
            return Ok(AlgebraicAnswer::Incomplete(reason));
        }
    };
    let integrator = Integrator {
        ctx,
        variable,
        method: Method::Algorithms,
        rubi_depth: None,
        citations: Default::default(),
        partial_guards: None,
    };
    let Some(answer) = writing::expression(&integrator, &k, &read, &found)? else {
        return Ok(AlgebraicAnswer::Unconfirmed);
    };
    let answer = integrator.with_derivative_guards(answer)?;
    Ok(if integrator.checked_candidate(integrand, answer)? {
        AlgebraicAnswer::Elementary(answer)
    } else {
        AlgebraicAnswer::Unconfirmed
    })
}

/// The result with Verin's error.
fn checked<T>(result: functions::Result<T>) -> Result<T, Error> {
    result.map_err(|error| match error {
        functions::Error::Interrupted(interrupt) => interrupt.into(),
        functions::Error::Undecided => Error::new(ErrorKind::SolutionNotFound, error.to_string()),
        _ => Error::new(ErrorKind::Internal, error.to_string()),
    })
}
