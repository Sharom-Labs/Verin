//! The Risch algorithm for towers of logarithms, arctangents, exponentials,
//! and tangents over ℚ(x), in any order and height. It rests on one function,
//! [`Tower::solutions`]: a basis over ℚ of all solutions of the parametric
//! Risch equation, found one level at a time with the whole solution space
//! carried along. See docs/design/risch-completion.md.
//!
//! Written from the mathematics in Bronstein, *Symbolic Integration I*,
//! chapters 5 to 9.
use super::*;
use crate::polynomial::Pair;
use verin_kernel::{ErrorKind, Rational, StandardDomain};

mod bounds;
mod equation;
mod linear;
mod read;
mod reduce;
mod scalars;
mod tower;
mod write;

use equation::Solution;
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

/// An antiderivative, a proof that there is no elementary one, or neither.
/// The antiderivative is not checked here.
pub(super) fn decide(b: &Builder<'_, '_>, e: Expr) -> Result<super::tower::Decision<Expr>, Error> {
    use super::tower::Decision;
    match integrate_in_tower(b, e) {
        Ok(answer) => Ok(Decision::Elementary(answer)),
        Err(Stop::NotElementary(reason)) => Ok(Decision::NonElementary(
            super::tower::Obstruction::General(reason),
        )),
        Err(Stop::Unsupported) => Ok(Decision::Unsupported),
        Err(Stop::Failed(error)) => Err(error),
    }
}

fn integrate_in_tower(b: &Builder<'_, '_>, e: Expr) -> Outcome<Expr> {
    let Some(plan) = read::plan(b, e)? else {
        return Err(Stop::Unsupported);
    };
    let k = K::new(b.ctx, plan.variables());
    let reading = read::read(b, &k, &plan, e)?;
    let answer = reduce::integrate(&reading.tower, &reading.value)?;
    write::Writer::new(b, &k, reading.symbols)?.answer(&answer)
}

/// An answer is used only if the independent derivative check accepts it.
fn integrate(i: &Integrator<'_, '_>, e: Expr) -> Result<Option<Expr>, Error> {
    let b = i.builder(vec![])?;
    let super::tower::Decision::Elementary(answer) = decide(&b, e)? else {
        return Ok(None);
    };
    let answer = i.with_derivative_guards(answer)?;
    Ok(i.checked_candidate(e, answer)?.then_some(answer))
}

/// Integrates terms that every other method left, one by one and then the
/// sum of the rest, which can be elementary when its terms are not. Moves
/// each success from `terms` to `known`.
pub(crate) fn integrate_terms(
    i: &Integrator<'_, '_>,
    terms: &mut Vec<Expr>,
    known: &mut Vec<Expr>,
) -> Result<(), Error> {
    let mut index = 0;
    while index < terms.len() {
        match integrate(i, terms[index])? {
            Some(answer) => {
                known.push(answer);
                terms.remove(index);
            }
            None => index += 1,
        }
    }
    if terms.len() > 1 {
        let sum = i.builder(vec![])?.add(terms)?;
        if let Some(answer) = integrate(i, sum)? {
            known.push(answer);
            terms.clear();
        }
    }
    Ok(())
}
