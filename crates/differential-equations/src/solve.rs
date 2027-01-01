//! The order in which the methods are tried.

use verin_kernel::Error;

use crate::problem::{Answer, Completeness, Equation, Solver};
use crate::{first_order, higher_order, linear};

/// The solutions of `equation` that the methods find, each checked.
///
/// Series are not among the methods: see [`crate::series`].
pub fn solve(solver: &Solver<'_, '_>, equation: &Equation) -> Result<Answer, Error> {
    let order = equation.order();
    if order == 0 {
        // No derivative: an equation between values, for `solve`.
        return Ok(Answer::default());
    }
    if order == 1 {
        return first_order::solve(solver, equation);
    }
    match linear::coefficients(solver, equation) {
        Ok(Some((coefficients, right))) => {
            let mut answer = linear::solve(solver, equation, &coefficients, right)?;
            if !answer.has_general() {
                merge(&mut answer, higher_order::solve(solver, equation)?);
            }
            Ok(answer)
        }
        Ok(None) => higher_order::solve(solver, equation),
        Err(error) if crate::is_recoverable(&error) => higher_order::solve(solver, equation),
        Err(error) => Err(error),
    }
}

fn merge(answer: &mut Answer, mut other: Answer) {
    answer.families.append(&mut other.families);
    answer.special.append(&mut other.special);
    answer.unproved.append(&mut other.unproved);
    answer.attempts.append(&mut other.attempts);
    if answer.completeness == Completeness::NotProved {
        answer.completeness = other.completeness;
    }
}
