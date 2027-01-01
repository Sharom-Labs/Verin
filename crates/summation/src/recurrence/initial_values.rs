//! The sequence that satisfies a recurrence and has given values.
//!
//! A recurrence of order `r` for `n ≥ m` determines `y(n+r)` only where its
//! leading coefficient is not zero. At an integer root `n ≥ m` of it,
//! `y(n+r)` is free and has to be given, and the recurrence says something
//! about the values before instead. So the values are first computed one by
//! one past all such indices, and the closed form is fitted to as many
//! values as the order there. From that point on it is the sequence, by
//! induction; before, the values themselves are the answer.

use std::collections::BTreeMap;

use verin_kernel::Error;

use super::complete::complete_solutions;
use super::constant_coefficients::constant_coefficient_solutions;
use super::hypergeometric::hypergeometric_solutions;
use super::particular::{Particular, particular_solution};
use super::{Recurrence, check};
use crate::Limit;
use crate::field::{
    ConstantField, ExtensionField, Field, FunctionField, integer_roots, is_work_limit,
};
use crate::linear_algebra;
use crate::polynomial;
use crate::sequence::{Sequence, Term};

/// The most values that are computed one by one.
pub const WINDOW: i64 = 1 << 11;

/// `Σ aᵢ(n) y(n+i) = g(n)` for `n ≥ from`, with values of `y` at some
/// indices.
#[derive(Clone, Debug)]
pub struct Problem<E> {
    pub recurrence: Recurrence<E>,
    /// The right side, which starts at or before `from`.
    pub right: Sequence<E>,
    pub from: i64,
    pub values: BTreeMap<i64, E>,
}

impl<E: Clone + PartialEq + std::fmt::Debug> Problem<E> {
    /// A homogeneous recurrence with values from `from` on.
    pub fn homogeneous(recurrence: Recurrence<E>, from: i64, values: Vec<E>) -> Self {
        Problem {
            recurrence,
            right: Sequence {
                from,
                terms: Vec::new(),
            },
            from,
            values: (from..).zip(values).collect(),
        }
    }
}

#[derive(Clone, Debug)]
pub enum Solution<E> {
    /// The only solution: `values` from the first index on, then the
    /// sequence.
    Unique {
        values: Vec<E>,
        sequence: Sequence<E>,
    },
    /// The recurrence and the values before do not determine the value at
    /// this index, and it was not given. Values given later, or a later
    /// index where the leading coefficient vanishes, can still do so.
    Free { index: i64 },
    /// No sequence has the given values: the value at this index, or the
    /// recurrence that ends there, contradicts those before.
    Impossible { index: i64 },
    /// The solution is not a sum of hypergeometric terms with the products
    /// that were found. With no limit, it is none at all.
    NoClosedForm { limit: Option<Limit> },
}

/// Solves the recurrence and fits the values.
pub fn solve<K: ConstantField>(
    k: &K,
    problem: &Problem<K::Element>,
) -> Result<Solution<K::Element>, Error> {
    match solve_within_work(k, problem) {
        Err(error) if is_work_limit(&error) => Ok(Solution::NoClosedForm {
            limit: Some(Limit::Work),
        }),
        other => other,
    }
}

fn solve_within_work<K: ConstantField>(
    k: &K,
    problem: &Problem<K::Element>,
) -> Result<Solution<K::Element>, Error> {
    let recurrence = &problem.recurrence;
    let (basis, delay, limit) = match constant_coefficient_solutions(k, recurrence)? {
        Some(found) => (
            found.basis,
            found.delay,
            k.is_generic().then_some(Limit::Parameters),
        ),
        None => {
            let mut found = hypergeometric_solutions(k, recurrence)?;
            if matches!(found.limit, Some(Limit::Factors | Limit::Candidates)) {
                let complete = complete_solutions(k, recurrence)?.solutions;
                if complete.dimension() >= found.dimension() {
                    found = complete;
                }
            }
            let (_, delay) = recurrence.without_low_zeros(k)?;
            (found.basis(k)?, delay, found.limit)
        }
    };
    let (particular, exhaustive) = match particular_solution(k, recurrence, &problem.right)? {
        Particular::Found(sequence) => (Some(sequence), true),
        // With one term, a solution in hypergeometric terms has a part
        // with the same products that solves the recurrence alone. Several
        // terms could be similar to each other, so there nothing is said.
        Particular::NotFound { exhaustive, .. } => {
            (None, exhaustive && problem.right.terms.len() == 1)
        }
    };
    fit(
        k,
        problem,
        &basis,
        delay,
        particular.as_ref(),
        limit.or((!exhaustive).then_some(Limit::Degree)),
    )
}

/// Fits `particular + Σ cⱼ basisⱼ` to the values. `limit` says why the
/// solutions of the homogeneous recurrence may not all be in the span.
pub fn fit<K: ConstantField>(
    k: &K,
    problem: &Problem<K::Element>,
    basis: &[Term<K::Element>],
    delay: usize,
    particular: Option<&Sequence<K::Element>>,
    limit: Option<Limit>,
) -> Result<Solution<K::Element>, Error> {
    let recurrence = &problem.recurrence;
    let order = recurrence.order();
    if problem.right.from > problem.from {
        return Err(crate::invalid(
            "right",
            "the right side must be defined at every index of the recurrence",
        ));
    }
    if let Some((index, _)) = problem.values.first_key_value()
        && *index < problem.from
    {
        return Err(crate::invalid(
            "values",
            "a value is given before the first index of the recurrence",
        ));
    }

    // The first index from which nothing is singular.
    let mut start = problem.from.saturating_add(delay as i64);
    let mut pass = |indices: Vec<i64>| {
        if let Some(last) = indices.last() {
            start = start.max(last.saturating_add(1));
        }
    };
    pass(integer_roots(k, recurrence.leading())?);
    for term in basis {
        pass(term.singular_indices(k)?);
    }
    for term in particular.iter().flat_map(|sequence| &sequence.terms) {
        pass(term.singular_indices(k)?);
    }
    // Where the lowest coefficient vanishes, the values from there on forget
    // one before: a solution outside the span can enter it. Past the last
    // such index each value determines the one before, so that a solution
    // not in the span there never is.
    let (reduced, _) = recurrence.without_low_zeros(k)?;
    let settled = integer_roots(k, &reduced.coefficients()[0])?
        .last()
        .map_or(start, |last| start.max(last.saturating_add(1)));
    let given = problem
        .values
        .last_key_value()
        .map_or(problem.from, |(index, _)| *index);
    let (all, particular, constants) = loop {
        let length = start
            .max(given)
            .checked_sub(problem.from)
            .and_then(|length| length.checked_add(order as i64 + 1));
        let Some(length) = length.filter(|length| *length <= WINDOW) else {
            return Ok(Solution::NoClosedForm {
                limit: Some(Limit::Window),
            });
        };
        let all = match first_values(k, problem, length as usize)? {
            Ok(all) => all,
            Err(obstacle) => return Ok(obstacle),
        };
        let Some(particular) = particular else {
            return Ok(Solution::NoClosedForm { limit });
        };
        let particular = particular.starting_at(k, start)?;
        let mut rows = vec![Vec::with_capacity(basis.len()); order];
        for term in basis {
            let alone = Sequence {
                from: start,
                terms: vec![term.clone()],
            };
            for (row, value) in rows.iter_mut().zip(alone.values(k, order)?) {
                row.push(value);
            }
        }
        let skipped = (start - problem.from) as usize;
        let mut right = Vec::with_capacity(order);
        for (value, known) in all[skipped..].iter().zip(particular.values(k, order)?) {
            right.push(k.subtract(value, &known)?);
        }
        if let Some(constants) = linear_algebra::solve(k, &rows, &right, basis.len())? {
            break (all, particular, constants);
        }
        if settled <= start {
            return Ok(Solution::NoClosedForm { limit });
        }
        start = settled;
    };
    let skipped = (start - problem.from) as usize;
    let mut terms = particular.terms;
    for (term, constant) in basis.iter().zip(&constants) {
        if !k.is_zero(constant) {
            add_term(k, &mut terms, term, constant)?;
        }
    }
    terms.retain(|term| !term.multiplier.numerator.is_zero());
    let sequence = Sequence { from: start, terms };
    let values = all[..skipped].to_vec();
    if !check::solves(k, problem, &values, &sequence)? {
        return Err(crate::internal(
            "the solution of a recurrence fails its check",
        ));
    }
    Ok(Solution::Unique { values, sequence })
}

/// Adds `scale · term` to the term with the same products, if there is one.
fn add_term<K: ConstantField>(
    k: &K,
    terms: &mut Vec<Term<K::Element>>,
    term: &Term<K::Element>,
    scale: &K::Element,
) -> Result<(), Error> {
    let extension = ExtensionField::new(k, &term.modulus)?;
    let functions = FunctionField::new(&extension);
    let multiplier = functions.scale(&term.multiplier, &extension.embed(scale))?;
    if let Some(same) = terms.iter_mut().find(|other| {
        other.modulus == term.modulus
            && other.numerator == term.numerator
            && other.denominator == term.denominator
    }) {
        same.multiplier = functions.add(&same.multiplier, &multiplier)?;
    } else {
        terms.push(Term {
            multiplier,
            ..term.clone()
        });
    }
    Ok(())
}

/// The first `length` values, or why there are none.
#[allow(clippy::type_complexity)]
fn first_values<K: ConstantField>(
    k: &K,
    problem: &Problem<K::Element>,
    length: usize,
) -> Result<Result<Vec<K::Element>, Solution<K::Element>>, Error> {
    let order = problem.recurrence.order();
    let right = problem
        .right
        .starting_at(k, problem.from)?
        .values(k, length.saturating_sub(order))?;
    let mut all: Vec<K::Element> = Vec::with_capacity(length);
    for place in 0..length {
        k.check()?;
        let index = problem.from + place as i64;
        let given = problem.values.get(&index);
        let Some(start) = place.checked_sub(order) else {
            match given {
                Some(value) => all.push(value.clone()),
                None => return Ok(Err(Solution::Free { index })),
            }
            continue;
        };
        let n = k.integer(problem.from + start as i64)?;
        let mut rest = right[start].clone();
        for (a, value) in problem.recurrence.coefficients()[..order]
            .iter()
            .zip(&all[start..])
        {
            let part = k.multiply(&polynomial::evaluate(k, a, &n)?, value)?;
            rest = k.subtract(&rest, &part)?;
        }
        let leading = polynomial::evaluate(k, problem.recurrence.leading(), &n)?;
        if k.is_zero(&leading) {
            if !k.is_zero(&rest) {
                return Ok(Err(Solution::Impossible { index }));
            }
            match given {
                Some(value) => all.push(value.clone()),
                None => return Ok(Err(Solution::Free { index })),
            }
            continue;
        }
        let value = k.divide(&rest, &leading)?;
        if given.is_some_and(|given| *given != value) {
            return Ok(Err(Solution::Impossible { index }));
        }
        all.push(value);
    }
    Ok(Ok(all))
}
