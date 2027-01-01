//! Quantifier elimination: an equivalent condition on the free variables.

use verin_execution::Run;
use verin_polynomials::PolynomialError;

use crate::counted;
use crate::decide::{self, Existence, Outcome, settle};
use crate::decomposition::{Decomposition, FreeCell, Place, Projection, Quantifier, describe};
use crate::formula::Formula;
use crate::limits::{Limit, Limits, Stop, Work};
use crate::order;
use crate::point::Coordinate;
use crate::substitution;

/// A formula with quantifiers in front. Variables that are not bound are
/// free, and no variable is bound twice.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantifiedFormula {
    pub variable_count: usize,
    /// Outermost first.
    pub prefix: Vec<(Quantifier, usize)>,
    pub formula: Formula,
}

/// From this many atoms on, a formula found by substitution is written anew
/// from the signs of its cells, if that makes it shorter.
const ATOMS_TO_REWRITE: usize = 8;

/// A quantifier-free formula equivalent to `problem` for all real values of
/// the free variables; [`Formula::True`] or [`Formula::False`] when there are
/// none.
///
/// Inner variables go by virtual substitution while their degree allows, the
/// others by cylindrical decomposition. The result rests on the theorems of
/// those methods; there is no certificate for an equivalence.
pub fn eliminate_quantifiers(
    problem: &QuantifiedFormula,
    limits: &Limits,
    run: &Run,
) -> Result<Outcome<Formula>, PolynomialError> {
    check(problem)?;
    settle(eliminate(problem, &Work::new(run, limits)))
}

/// An interval of solutions, or a single one when both ends are equal and
/// belong to it. `None` is an infinite end.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SolutionInterval {
    pub lower: Option<Coordinate>,
    pub lower_is_included: bool,
    pub upper: Option<Coordinate>,
    pub upper_is_included: bool,
}

/// The values of `variable`, the only free one, for which `problem` holds:
/// disjoint intervals, ascending, that don't touch.
pub fn solution_intervals(
    problem: &QuantifiedFormula,
    variable: usize,
    limits: &Limits,
    run: &Run,
) -> Result<Outcome<Vec<SolutionInterval>>, PolynomialError> {
    check(problem)?;
    let free = free_variables(problem);
    let bound = problem.prefix.iter().any(|(_, other)| *other == variable);
    if variable >= problem.variable_count || bound || free.iter().any(|&other| other != variable) {
        return Err(PolynomialError::DifferentRings);
    }
    let work = Work::new(run, limits);
    settle(cells_of_one(problem, variable, Visit::All, &work).map(|cells| join_neighbors(&cells)))
}

pub(crate) fn check(problem: &QuantifiedFormula) -> Result<(), PolynomialError> {
    decide::check_ring(&problem.formula, problem.variable_count)?;
    for (index, (_, variable)) in problem.prefix.iter().enumerate() {
        let again = problem.prefix[..index]
            .iter()
            .any(|(_, other)| other == variable);
        if *variable >= problem.variable_count || again {
            return Err(PolynomialError::DifferentRings);
        }
    }
    Ok(())
}

fn free_variables(problem: &QuantifiedFormula) -> Vec<usize> {
    (0..problem.variable_count)
        .filter(|&variable| {
            problem.formula.mentions(variable)
                && !problem.prefix.iter().any(|(_, bound)| *bound == variable)
        })
        .collect()
}

fn eliminate(problem: &QuantifiedFormula, work: &Work<'_>) -> Result<Formula, Stop> {
    counted::count_question(&problem.formula, work)?;
    if free_variables(problem).is_empty()
        && let Some(answer) = decide_closed(problem, work)?
    {
        return Ok(Formula::from_bool(answer));
    }
    let smaller = substitute_inner(problem, work)?;
    let free = free_variables(&smaller);
    if smaller.prefix.is_empty() {
        let formula = smaller.formula;
        if free.len() != 1 && formula.atoms().len() < ATOMS_TO_REWRITE {
            return Ok(formula);
        }
        let plain = QuantifiedFormula {
            variable_count: problem.variable_count,
            prefix: Vec::new(),
            formula,
        };
        // Rewriting only shortens; a limit there leaves the formula as it is.
        let own = work.fresh();
        return match by_decomposition(&plain, &own) {
            Ok(shorter) if shorter.atoms().len() < plain.formula.atoms().len() => Ok(shorter),
            Ok(_) | Err(Stop::Limit(_)) => Ok(plain.formula),
            Err(error) => Err(error),
        };
    }
    by_decomposition(&smaller, work)
}

/// A closed problem with one kind of quantifier, by the methods that keep
/// certificates; `None` for mixed quantifiers.
fn decide_closed(problem: &QuantifiedFormula, work: &Work<'_>) -> Result<Option<bool>, Stop> {
    let same = |wanted: Quantifier| problem.prefix.iter().all(|(kind, _)| *kind == wanted);
    let formula = if same(Quantifier::Exists) {
        problem.formula.clone()
    } else if same(Quantifier::ForAll) {
        problem.formula.negate()
    } else {
        return Ok(None);
    };
    let found = decide::exists(&formula, problem.variable_count, work)?;
    let possible = matches!(found, Existence::Possible(_));
    Ok(Some(possible == same(Quantifier::Exists)))
}

/// The same problem with the innermost variables removed by virtual
/// substitution, as far as it goes. The order within a block of equal
/// quantifiers is free.
pub(crate) fn substitute_inner(
    problem: &QuantifiedFormula,
    work: &Work<'_>,
) -> Result<QuantifiedFormula, Stop> {
    let mut problem = problem.clone();
    loop {
        problem
            .prefix
            .retain(|(_, variable)| problem.formula.mentions(*variable));
        let Some(&(kind, _)) = problem.prefix.last() else {
            return Ok(problem);
        };
        let block = problem
            .prefix
            .iter()
            .rev()
            .take_while(|(other, _)| *other == kind)
            .count();
        let start = problem.prefix.len() - block;
        let body = match kind {
            Quantifier::Exists => problem.formula.clone(),
            Quantifier::ForAll => problem.formula.negate(),
        };
        let mut progress = false;
        for variable in order::substitution_order(&body, problem.variable_count) {
            let Some(place) = problem.prefix[start..]
                .iter()
                .position(|(_, bound)| *bound == variable)
            else {
                continue;
            };
            let own = work.fresh();
            match substitution::eliminate_exists(&body, variable, &own) {
                Ok(Some(result)) => {
                    problem.formula = match kind {
                        Quantifier::Exists => result,
                        Quantifier::ForAll => result.negate(),
                    };
                    problem.prefix.remove(start + place);
                    progress = true;
                    break;
                }
                // Too large or of too high degree: leave it to the cells.
                Ok(None) | Err(Stop::Limit(_)) => {}
                Err(error) => return Err(error),
            }
        }
        if !progress {
            return Ok(problem);
        }
    }
}

/// The variables in the order of decomposition: free ones, then the blocks of
/// the prefix, each block in a good order for projection.
fn decomposition_order(
    problem: &QuantifiedFormula,
    free: &[usize],
) -> (Vec<usize>, Vec<Quantifier>) {
    let by_weight = order::elimination_order(&problem.formula, problem.variable_count);
    let mut names: Vec<usize> = by_weight
        .iter()
        .copied()
        .filter(|variable| free.contains(variable))
        .collect();
    let mut quantifiers = Vec::new();
    for block in problem.prefix.chunk_by(|a, b| a.0 == b.0) {
        for &variable in &by_weight {
            if let Some((kind, _)) = block.iter().find(|(_, bound)| *bound == variable) {
                names.push(variable);
                quantifiers.push(*kind);
            }
        }
    }
    (names, quantifiers)
}

fn by_decomposition(problem: &QuantifiedFormula, work: &Work<'_>) -> Result<Formula, Stop> {
    let free = free_variables(problem);
    let (names, quantifiers) = decomposition_order(problem, &free);
    let mut target = vec![0; problem.variable_count];
    for (place, &name) in names.iter().enumerate() {
        target[name] = place;
    }
    let formula = problem.formula.rename(&target, names.len(), work.run())?;
    // With all derivatives of the factors in the free variables, the signs
    // tell any two cells apart (Thom's lemma), unless a factor vanishes on a
    // whole line, which takes three free variables. So the second try succeeds
    // or that is what stops it.
    for derivatives in [0, free.len()] {
        let projection = Projection::new(names.len(), &formula, false, derivatives, work)?;
        let mut decomposition = Decomposition {
            projection: &projection,
            formula: &formula,
            free: free.len(),
            quantifiers: &quantifiers,
            open_cells_only: false,
            first_only: false,
            descending: false,
            cells: Vec::new(),
        };
        let (truth, _) = decomposition.run(work)?;
        if free.is_empty() {
            return Ok(Formula::from_bool(truth));
        }
        if let Some(result) = describe(&projection, free.len(), &decomposition.cells, work)? {
            return result.rename(&names, problem.variable_count, work.run());
        }
    }
    Err(Stop::Limit(Limit::VanishingPolynomial))
}

/// Which cells of a line to visit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Visit {
    All,
    /// Up to the lowest one that holds.
    FromBelow,
    /// Down to the highest one that holds.
    FromAbove,
}

/// The cells of the line of `variable`, the only free one.
pub(crate) fn cells_of_one(
    problem: &QuantifiedFormula,
    variable: usize,
    visit: Visit,
    work: &Work<'_>,
) -> Result<Vec<FreeCell>, Stop> {
    counted::count_question(&problem.formula, work)?;
    let problem = substitute_inner(problem, work)?;
    let (names, quantifiers) = decomposition_order(&problem, &[variable]);
    let names = if names.first() == Some(&variable) {
        names
    } else {
        // The variable dropped out; its line is one cell.
        std::iter::once(variable).chain(names).collect()
    };
    let mut target = vec![0; problem.variable_count];
    for (place, &name) in names.iter().enumerate() {
        target[name] = place;
    }
    let formula = problem.formula.rename(&target, names.len(), work.run())?;
    let projection = Projection::new(names.len(), &formula, false, 0, work)?;
    let mut decomposition = Decomposition {
        projection: &projection,
        formula: &formula,
        free: 1,
        quantifiers: &quantifiers,
        open_cells_only: false,
        first_only: visit != Visit::All,
        descending: visit == Visit::FromAbove,
        cells: Vec::new(),
    };
    decomposition.run(work)?;
    Ok(decomposition.cells)
}

/// The cells that hold, neighbors joined. The cells are all cells of a line,
/// ascending.
fn join_neighbors(cells: &[FreeCell]) -> Vec<SolutionInterval> {
    let mut intervals: Vec<SolutionInterval> = Vec::new();
    let mut before_held = false;
    for cell in cells {
        let held = std::mem::replace(&mut before_held, cell.holds);
        if !cell.holds {
            continue;
        }
        let (lower, upper, included) = match cell.places.first() {
            Some(Place::Section(value)) => (Some(value.clone()), Some(value.clone()), true),
            Some(Place::Sector(lower, upper)) => (lower.clone(), upper.clone(), false),
            None => continue,
        };
        match intervals.last_mut() {
            Some(last) if held => {
                last.upper = upper;
                last.upper_is_included = included;
            }
            _ => intervals.push(SolutionInterval {
                lower,
                lower_is_included: included,
                upper,
                upper_is_included: included,
            }),
        }
    }
    intervals
}
