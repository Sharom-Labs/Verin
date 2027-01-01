//! The Risch algorithm for towers of logarithms, arctangents, exponentials,
//! and tangents over ℚ(letters)(x), in any order and height. It rests on one function,
//! [`Tower::solutions`]: a basis over the constants of all solutions of the parametric
//! Risch equation, found one level at a time with the whole solution space
//! carried along. See docs/design/risch-completion.md.
//!
//! Written from the mathematics in Bronstein, *Symbolic Integration I*,
//! chapters 5 to 9.
use super::*;
use crate::operation::Method;
use crate::polynomial::Pair;
use verin_kernel::{ErrorKind, Rational, StandardDomain};
use verin_polynomials::MultivariateIntegerPolynomial as Multi;

mod bounds;
mod certificate;
mod equation;
mod functions;
mod letters;
mod linear;
mod logarithmic;
mod read;
mod reduce;
mod scalars;
mod shapes;
mod tower;
mod write;

use equation::Solution;
use letters::{Letters, Use};
use reduce::Allowed;
pub use reduce::ExceptionalValues;
pub(super) use reduce::Obstruction;
use scalars::Scalars;
use tower::{Generator, Kind, Tower, evaluate, least_common_multiple};

/// Degrees and pole orders that only a resonance asks for, not the input.
const LARGEST_RESONANCE: i64 = 128;
/// Dense degrees in one generator.
const LARGEST_DEGREE: usize = 4096;
/// Squarefree denominators above this degree need too large a resultant.
const LARGEST_RESULTANT: usize = 24;
/// Generators besides the integration variable.
const MOST_GENERATORS: usize = 8;

/// Why a computation ended without a value. Only the integration algorithm
/// itself may state [`Stop::NotElementary`].
enum Stop {
    Unsupported,
    NotElementary(Obstruction),
    Failed(Error),
}
type Outcome<T> = Result<T, Stop>;

impl From<Error> for Stop {
    fn from(error: Error) -> Self {
        // A cutoff of the polynomial arithmetic says nothing about the
        // integral, and no generator here has a reducible modulus.
        if matches!(error.kind, ErrorKind::SolutionNotFound) || crate::field::is_not_a_field(&error)
        {
            return Stop::Unsupported;
        }
        Stop::Failed(error)
    }
}

/// An antiderivative as an expression.
struct Integral {
    value: Expr,
    /// The expressions of the field's variables.
    parameters: Vec<Expr>,
    /// Polynomials in the letters. Where one of them vanishes, the value
    /// can be undefined though the integral exists.
    conditions: Vec<Multi>,
}

enum Found {
    Elementary(Integral),
    /// Not elementary, and an integral with other functions if there is
    /// one.
    Other(Obstruction, Option<Integral>),
}

/// An antiderivative, a proof that there is no elementary one, or neither.
/// The antiderivative is not checked here. One that holds only under
/// conditions on letters is no answer for the caller, who has no place for
/// them.
pub(super) fn decide(b: &Builder<'_, '_>, e: Expr) -> Result<super::tower::Decision<Expr>, Error> {
    use super::tower::Decision;
    match integrate_in_tower(b, e) {
        Ok(Found::Elementary(answer)) if answer.conditions.is_empty() => {
            Ok(Decision::Elementary(answer.value))
        }
        Ok(Found::Other(reason, _)) | Err(Stop::NotElementary(reason)) => Ok(
            Decision::NonElementary(super::tower::Obstruction::General(reason)),
        ),
        Ok(Found::Elementary(_)) | Err(Stop::Unsupported) => Ok(Decision::Unsupported),
        Err(Stop::Failed(error)) => Err(error),
    }
}

/// What the algorithm says of one integrand.
#[derive(Debug)]
pub enum TowerIntegral {
    /// An elementary antiderivative, wherever none of the expressions is 0.
    Elementary { value: Expr, nonzero: Vec<Expr> },
    /// A proof, in words, that there is no elementary antiderivative, and
    /// perhaps one with other functions, under its conditions.
    NotElementary {
        reason: String,
        /// Empty without letters.
        exceptions: ExceptionalValues,
        other: Option<(Expr, Vec<Expr>)>,
    },
    /// The integrand is no element of an admitted tower, or a limit was
    /// reached. This says nothing about the integral.
    Undecided,
}

/// The algorithm by itself, for one integrand as written.
pub fn integrate_over_tower(
    ctx: &Ctx<'_>,
    integrand: Expr,
    variable: Expr,
) -> Result<TowerIntegral, Error> {
    let b = Builder {
        ctx,
        variable,
        parameters: Vec::new(),
        real: ctx
            .facts(variable)?
            .domain
            .standard
            .contains(StandardDomain::REALS),
    };
    let describe = |integral: Integral| -> Result<(Expr, Vec<Expr>), Error> {
        let b = Builder {
            ctx,
            variable,
            parameters: integral.parameters,
            real: false,
        };
        let conditions = integral
            .conditions
            .iter()
            .map(|c| build::parameter_polynomial(&b, c))
            .collect::<Result<Vec<_>, _>>()?;
        Ok((integral.value, conditions))
    };
    match integrate_in_tower(&b, integrand) {
        Ok(Found::Elementary(integral)) => {
            let (value, nonzero) = describe(integral)?;
            Ok(TowerIntegral::Elementary { value, nonzero })
        }
        Ok(Found::Other(reason, other)) => Ok(TowerIntegral::NotElementary {
            exceptions: match &reason {
                Obstruction::Generic { exceptions, .. } => exceptions.clone(),
                _ => ExceptionalValues::default(),
            },
            reason: reason.to_string(),
            other: other.map(describe).transpose()?,
        }),
        // Every proof comes with what it assumes, as above.
        Err(Stop::NotElementary(_)) => {
            Err(crate::internal("a proof was returned without its scope"))
        }
        Err(Stop::Unsupported) => Ok(TowerIntegral::Undecided),
        Err(Stop::Failed(error)) => Err(error),
    }
}

fn integrate_in_tower(b: &Builder<'_, '_>, e: Expr) -> Outcome<Found> {
    let Some(plan) = read::plan(b, e)? else {
        return Err(Stop::Unsupported);
    };
    let k = K::new(b.ctx, plan.variables());
    let letters = Letters::new(&k, plan.first_letter());
    let reading = read::read(b, &k, &letters, &plan, e)?;
    let (tower, f) = (&reading.tower, &reading.value);
    let reason = match reduce::integrate(tower, f, Allowed::Elementary) {
        Ok(answer) => {
            let writer = write::Writer::new(b, &k, &letters, &plan, reading.symbols)?;
            return Ok(Found::Elementary(writer.integral(&answer, &reading.value)?));
        }
        Err(Stop::NotElementary(reason)) => reason,
        Err(other) => return Err(other),
    };
    let reason = if letters.any() {
        let found = letters.exceptions(&k)?;
        let mut parameters = vec![b.variable; letters.first];
        parameters.extend_from_slice(&plan.letters);
        let names = Builder {
            ctx: b.ctx,
            variable: b.variable,
            parameters,
            real: false,
        };
        Obstruction::Generic {
            reason: Box::new(reason),
            scope: found.describe(&letters, &plan.letter_names(b.ctx)?),
            exceptions: found.values(&names)?,
        }
    } else {
        reason
    };
    let answer = match reduce::integrate(tower, f, Allowed::Special) {
        Ok(answer) => answer,
        Err(Stop::NotElementary(stronger @ Obstruction::WithFunctions(_))) => {
            return Ok(Found::Other(stronger, None));
        }
        Err(Stop::NotElementary(_) | Stop::Unsupported) => return Ok(Found::Other(reason, None)),
        Err(other) => return Err(other),
    };
    let writer = write::Writer::new(b, &k, &letters, &plan, reading.symbols)?;
    match writer.integral(&answer, &reading.value) {
        Ok(integral) => Ok(Found::Other(reason, Some(integral))),
        Err(Stop::Unsupported) => Ok(Found::Other(reason, None)),
        Err(other) => Err(other),
    }
}

/// An answer is used only if the independent derivative check accepts it.
/// `method="risch"` decides elementary integrals and gives no others.
/// Where a condition on the letters fails, the integrand is integrated again
/// at those values.
fn integrate(i: &Integrator<'_, '_>, e: Expr, depth: u32) -> Result<Option<Expr>, Error> {
    let b = i.builder(vec![])?;
    let integral = match integrate_in_tower(&b, e) {
        Ok(Found::Elementary(integral)) => integral,
        Ok(Found::Other(_, Some(integral))) if i.method == Method::Automatic => integral,
        Ok(Found::Other(_, _)) | Err(Stop::NotElementary(_) | Stop::Unsupported) => {
            return Ok(None);
        }
        Err(Stop::Failed(error)) => return Err(error),
    };
    let answer = i.with_derivative_guards(integral.value)?;
    if !i.checked_candidate(e, answer)? {
        return Ok(None);
    }
    if integral.conditions.is_empty() {
        return Ok(Some(answer));
    }
    let b = i.builder(integral.parameters)?;
    crate::cases::split(i, &b, e, answer, &integral.conditions, depth).map(Some)
}

/// Integrates terms that every other method left, one by one and then the
/// sum of the rest, which can be elementary when its terms are not. Moves
/// each success from `terms` to `known`.
pub(crate) fn integrate_terms(
    i: &Integrator<'_, '_>,
    depth: u32,
    terms: &mut Vec<Expr>,
    known: &mut Vec<Expr>,
) -> Result<(), Error> {
    let mut index = 0;
    while index < terms.len() {
        match integrate(i, terms[index], depth)? {
            Some(answer) => {
                known.push(answer);
                terms.remove(index);
            }
            None => index += 1,
        }
    }
    if terms.len() > 1 {
        let sum = i.builder(vec![])?.add(terms)?;
        if let Some(answer) = integrate(i, sum, depth)? {
            known.push(answer);
            terms.clear();
        }
    }
    Ok(())
}
