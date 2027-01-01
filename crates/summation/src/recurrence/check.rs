//! The check of an answer: a sequence put into its recurrence. It uses
//! only the arithmetic of rational functions, and nothing of how the
//! sequence was found.
//!
//! For terms with the same products, `Σ aᵢ(n) y(n+i) - g(n)` divided by the
//! product is a rational function, which must be zero. That is an identity
//! of numbers at every index where nothing vanishes that was divided by,
//! so these indices are checked as well. In Lean this is `field_simp` and
//! `ring` for each group of terms, `Finset.prod_range_succ` for the
//! products, and `Nat.le_induction` from the initial values on.

use verin_kernel::Error;

use super::Recurrence;
use super::initial_values::Problem;
use crate::field::{ConstantField, ExtensionField, Field, FunctionField, integer_roots};
use crate::polynomial;
use crate::sequence::{Sequence, lift};

/// Whether the sequence satisfies the recurrence, with the right side
/// `right`, at every index from `sequence.from` on.
pub fn satisfies<K: ConstantField>(
    k: &K,
    recurrence: &Recurrence<K::Element>,
    right: &Sequence<K::Element>,
    sequence: &Sequence<K::Element>,
) -> Result<bool, Error> {
    if right.from > sequence.from {
        return Ok(false);
    }
    let right = right.starting_at(k, sequence.from)?;
    for term in sequence.terms.iter().chain(&right.terms) {
        let last = term.singular_indices(k)?.last().copied();
        if last.is_some_and(|index| index >= sequence.from) {
            return Ok(false);
        }
    }
    let all: Vec<_> = sequence
        .terms
        .iter()
        .map(|term| (term, true))
        .chain(right.terms.iter().map(|term| (term, false)))
        .collect();
    let mut done = vec![false; all.len()];
    for index in 0..all.len() {
        if done[index] {
            continue;
        }
        k.check()?;
        let (group, _) = all[index];
        let extension = ExtensionField::new(k, &group.modulus)?;
        let functions = FunctionField::new(&extension);
        let ratio = group.ratio(&functions)?;
        let lifted = Recurrence::new(
            recurrence
                .coefficients()
                .iter()
                .map(|a| lift(k, &extension, a))
                .collect::<Result<Vec<_>, _>>()?,
        )?;
        let mut residual = functions.zero();
        for (other, (term, solution)) in all.iter().enumerate().skip(index) {
            if term.modulus != group.modulus
                || term.numerator != group.numerator
                || term.denominator != group.denominator
            {
                continue;
            }
            done[other] = true;
            let part = if *solution {
                lifted.apply_twisted(&functions, &ratio, &term.multiplier)?
            } else {
                functions.negate(&term.multiplier)?
            };
            residual = functions.add(&residual, &part)?;
        }
        if !functions.is_zero(&residual) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether the values, and then the sequence, solve the problem, and are
/// determined by it: `values` are those from `problem.from` up to
/// `sequence.from`.
///
/// Where the leading coefficient vanishes, the next value must be given;
/// everywhere else the recurrence determines it. From `sequence.from` on,
/// the leading coefficient never vanishes, and as many values as the order
/// agree, so all do.
pub fn solves<K: ConstantField>(
    k: &K,
    problem: &Problem<K::Element>,
    values: &[K::Element],
    sequence: &Sequence<K::Element>,
) -> Result<bool, Error> {
    let recurrence = &problem.recurrence;
    let order = recurrence.order();
    if problem.from.checked_add(values.len() as i64) != Some(sequence.from)
        || problem.right.from > problem.from
        || !satisfies(k, recurrence, &problem.right, sequence)?
    {
        return Ok(false);
    }
    let singular = integer_roots(k, recurrence.leading())?;
    if singular.iter().any(|index| *index >= sequence.from) {
        return Ok(false);
    }
    // All values up to the last one that is given or needed.
    let last = problem
        .values
        .keys()
        .next_back()
        .map_or(0, |index| (index - problem.from + 1).max(0) as usize);
    let count = (values.len() + order).max(last);
    let mut all = values.to_vec();
    all.extend(sequence.values(k, count - values.len())?);
    for (index, value) in &problem.values {
        let Some(place) = index
            .checked_sub(problem.from)
            .and_then(|place| usize::try_from(place).ok())
        else {
            return Ok(false);
        };
        if all.get(place) != Some(value) {
            return Ok(false);
        }
    }
    let right = problem
        .right
        .starting_at(k, problem.from)?
        .values(k, count.saturating_sub(order))?;
    for place in 0..count {
        let at = problem.from + place as i64;
        let Some(start) = place.checked_sub(order) else {
            if !problem.values.contains_key(&at) {
                return Ok(false);
            }
            continue;
        };
        let n = k.integer(problem.from + start as i64)?;
        let mut sum = k.negate(&right[start])?;
        for (a, value) in recurrence.coefficients().iter().zip(&all[start..]) {
            sum = k.add(&sum, &k.multiply(&polynomial::evaluate(k, a, &n)?, value)?)?;
        }
        if !k.is_zero(&sum) {
            return Ok(false);
        }
        if k.is_zero(&polynomial::evaluate(k, recurrence.leading(), &n)?)
            && !problem.values.contains_key(&at)
        {
            return Ok(false);
        }
    }
    Ok(true)
}
