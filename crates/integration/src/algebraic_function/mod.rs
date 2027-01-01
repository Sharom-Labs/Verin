//! Integrals of algebraic functions by Trager's algorithm
//! (`verin_algebraic_functions`, docs/design/algebraic-integration.md):
//! reading the integrand, and writing the answer with its conditions.
//!
//! No method of `integrate` calls this yet.

mod constants;
mod elliptic;
mod reading;
mod writing;

use verin_algebraic_functions as functions;
use verin_algebraic_functions::parametric::{Validity, integrate_with_letters};
use verin_kernel::{Ctx, Error, ErrorKind, Expr};

use crate::operation::{Integrator, Method};

pub use elliptic::{LegendreAnswer, integrate_in_legendre_form};
pub use functions::{IncompleteReason, Limits, Obstruction};

/// What is known about the integral of an algebraic function.
#[derive(Clone, Debug)]
pub enum AlgebraicAnswer {
    /// An antiderivative with every condition it needs, confirmed by the
    /// independent derivative check.
    Elementary(Expr),
    /// A proof that no elementary integral exists.
    NotElementary {
        obstruction: Obstruction,
        scope: Scope,
    },
    /// A limit on work or an unsupported curve: no statement.
    Incomplete(IncompleteReason),
    /// There is no elementary integral when constants like `√2` or `π` are
    /// taken for independent letters. They may have relations that change
    /// this: no statement.
    DependentConstants,
    /// The integrand is not an algebraic function of the variable.
    NotRead,
    /// An elementary integral exists, but the expression for it was not
    /// confirmed.
    Unconfirmed,
}

/// For which values of the symbols in the integrand a proof holds.
#[derive(Clone, Debug)]
pub enum Scope {
    /// For all that satisfy these conditions; without symbols there are
    /// none. Other values are not decided.
    Where(Vec<Expr>),
    /// For symbols that are independent of each other and of the variable:
    /// no formula in them is an integral. For single values there can be
    /// one, and which values these are is not known.
    Symbols,
}

/// Integrates `integrand`, an expression in roots of algebraic functions
/// of `variable`.
pub fn integrate_algebraic_function(
    ctx: &Ctx<'_>,
    integrand: Expr,
    variable: Expr,
    limits: &Limits,
) -> Result<AlgebraicAnswer, Error> {
    let Some(survey) = reading::survey(ctx, variable, integrand)? else {
        return Ok(AlgebraicAnswer::NotRead);
    };
    let needed = survey.degree();
    if needed > limits.field_degree {
        return Ok(AlgebraicAnswer::Incomplete(IncompleteReason::FieldDegree {
            needed,
            limit: limits.field_degree,
        }));
    }
    let integrator = Integrator {
        ctx,
        variable,
        method: Method::Algorithms,
        rubi_depth: None,
        citations: Default::default(),
        partial_guards: None,
    };
    let answer = if survey.letters.is_empty() {
        let k = functions::RationalField::new(ctx.run());
        let Some(read) = reading::read(ctx, &k, variable, &survey, integrand)? else {
            return Ok(AlgebraicAnswer::NotRead);
        };
        match checked(functions::integrate(&k, &read, limits))? {
            functions::Integral::Elementary(found) => {
                let real = checked(functions::real_logarithms(&k, &read, &found))?;
                writing::expression(&integrator, &k, &survey, &found, real.as_ref())?
            }
            functions::Integral::NotElementary(obstruction) => {
                return Ok(AlgebraicAnswer::NotElementary {
                    obstruction,
                    scope: Scope::Where(Vec::new()),
                });
            }
            functions::Integral::Incomplete(reason) => {
                return Ok(AlgebraicAnswer::Incomplete(reason));
            }
        }
    } else {
        let k = functions::ParameterField::new(ctx.run(), survey.letters.len());
        let Some(read) = reading::read(ctx, &k, variable, &survey, integrand)? else {
            return Ok(AlgebraicAnswer::NotRead);
        };
        let found = checked(integrate_with_letters(&k, &read, limits))?;
        match found.integral {
            // The expression says by itself where it is defined, and the
            // identity holds there.
            functions::Integral::Elementary(integral) => {
                let real = checked(functions::real_logarithms(&k, &read, &integral))?;
                writing::expression(&integrator, &k, &survey, &integral, real.as_ref())?
            }
            functions::Integral::NotElementary(obstruction) => {
                if !survey.has_independent_letters(ctx)? {
                    return Ok(AlgebraicAnswer::DependentConstants);
                }
                let scope = match found.validity {
                    Validity::Where(conditions) => {
                        let builder = integrator.builder(survey.letters.clone())?;
                        let conditions = conditions
                            .iter()
                            .map(|condition| constants::condition(&builder, condition))
                            .collect::<Result<_, Error>>()?;
                        Scope::Where(conditions)
                    }
                    Validity::Letters => Scope::Symbols,
                };
                return Ok(AlgebraicAnswer::NotElementary { obstruction, scope });
            }
            functions::Integral::Incomplete(reason) => {
                return Ok(AlgebraicAnswer::Incomplete(reason));
            }
        }
    };
    let Some(answer) = answer else {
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
