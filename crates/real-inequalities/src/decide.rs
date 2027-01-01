//! Whether a condition has real solutions, and whether it always holds.

use verin_arithmetic::Rational;
use verin_execution::Run;
use verin_polynomials::PolynomialError;

use crate::covering::{self, CoveringAnswer};
use crate::decomposition::{Decomposition, Projection, Quantifier, solve_fiber};
use crate::formula::Formula;
use crate::limits::{Limit, Limits, Stop, Work};
use crate::linear::{self, LinearAnswer};
use crate::order;
use crate::point::{Coordinate, Point};
use crate::polynomial;
use crate::reduction::{self, SolvedEquation};
use crate::substitution;
use crate::witness::{Reason, Refutation, Verification, Witness, inverse};

/// The covering method is tried first up to this many variables; above it,
/// virtual substitution removes variables as long as it can.
const COVERING_VARIABLES: usize = 3;

/// A result, or the limit that stopped the search for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome<T> {
    Done(T),
    Undecided(Limit),
}

pub(crate) fn settle<T>(result: Result<T, Stop>) -> Result<Outcome<T>, PolynomialError> {
    match result {
        Ok(value) => Ok(Outcome::Done(value)),
        Err(Stop::Limit(limit)) => Ok(Outcome::Undecided(limit)),
        Err(Stop::Error(error)) => Err(error),
    }
}

/// Whether solutions exist.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Existence {
    Possible(Witness),
    Impossible(Refutation),
}

/// Whether a condition holds everywhere.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Always {
    /// The refutation is of the negated condition.
    Holds(Refutation),
    FailsAt(Witness),
}

/// Whether some real values of `x_0, ..., x_(count-1)` satisfy `formula`.
///
/// Equations are used up, parts that share no variable are treated apart,
/// linear parts go to the simplex method, and the rest to virtual
/// substitution, cylindrical coverings, and cylindrical decomposition, in an
/// order that depends on the number of variables. The answer has passed its
/// check, except for [`Reason::Decomposition`], which has none.
///
/// Every polynomial of `formula` has `count` variables; otherwise the error is
/// [`PolynomialError::DifferentRings`].
pub fn sometimes(
    formula: &Formula,
    count: usize,
    limits: &Limits,
    run: &Run,
) -> Result<Outcome<Existence>, PolynomialError> {
    check_ring(formula, count)?;
    settle(exists(formula, count, &Work::new(run, limits)))
}

/// Whether all real values satisfy `formula`; otherwise a counterexample.
pub fn always(
    formula: &Formula,
    count: usize,
    limits: &Limits,
    run: &Run,
) -> Result<Outcome<Always>, PolynomialError> {
    Ok(match sometimes(&formula.negate(), count, limits, run)? {
        Outcome::Done(Existence::Possible(witness)) => Outcome::Done(Always::FailsAt(witness)),
        Outcome::Done(Existence::Impossible(refutation)) => {
            Outcome::Done(Always::Holds(refutation))
        }
        Outcome::Undecided(limit) => Outcome::Undecided(limit),
    })
}

pub(crate) fn check_ring(formula: &Formula, count: usize) -> Result<(), PolynomialError> {
    if formula
        .atoms()
        .iter()
        .any(|atom| atom.polynomial().variable_count() != count)
    {
        return Err(PolynomialError::DifferentRings);
    }
    Ok(())
}

pub(crate) fn exists(formula: &Formula, count: usize, work: &Work<'_>) -> Result<Existence, Stop> {
    let found = search(formula, count, work)?;
    // The check has its own steps, so that a long search doesn't starve it.
    let own = Work::new(work.run(), work.limits());
    let accepted = match &found {
        Existence::Possible(witness) => witness.verify(formula, &own)?,
        Existence::Impossible(refutation) => {
            refutation.verify(formula, count, &own)? != Verification::Invalid
        }
    };
    if accepted {
        Ok(found)
    } else {
        Err(Stop::Limit(Limit::CertificateRejected))
    }
}

/// A point of some of the variables: coordinate `k` is `x_(names[k])`.
struct Partial {
    names: Vec<usize>,
    point: Point,
}

enum PartAnswer {
    Possible(Partial),
    Impossible(Reason),
}

fn search(formula: &Formula, count: usize, work: &Work<'_>) -> Result<Existence, Stop> {
    let impossible = |equations: Vec<SolvedEquation>, conjuncts, reason| {
        Existence::Impossible(Refutation {
            equations,
            conjuncts,
            reason,
        })
    };
    if *formula == Formula::False {
        return Ok(impossible(Vec::new(), None, Reason::Evident));
    }
    // The linear parts alone may contradict, whatever the others say.
    let system = linear::read(formula, count);
    match linear::decide(&system, work)? {
        LinearAnswer::Impossible(refutation) => {
            return Ok(impossible(Vec::new(), None, Reason::Linear(refutation)));
        }
        LinearAnswer::Possible(values) if system.is_complete => {
            return Ok(Existence::Possible(rational_witness(values)));
        }
        LinearAnswer::Possible(_) => {}
    }
    let mut equations = Vec::new();
    let mut stages = Vec::new();
    let mut rest = formula.clone();
    while let Some(equation) = reduction::find_equation(&rest)? {
        let Some(next) = reduction::use_equation(&rest, &equation, work.run())? else {
            break;
        };
        stages.push((equation.variable, rest));
        equations.push(equation);
        rest = next;
        if rest == Formula::False {
            return Ok(impossible(equations, None, Reason::Evident));
        }
    }
    let mut partial = Partial {
        names: Vec::new(),
        point: Point::new(count),
    };
    let mut stopped = None;
    for group in reduction::components(&rest, count) {
        let Some(part) = reduction::select(&rest, &group) else {
            continue;
        };
        match decide_part(&part, count, work) {
            Ok(PartAnswer::Impossible(reason)) => {
                return Ok(impossible(equations, Some(group), reason));
            }
            Ok(PartAnswer::Possible(solution)) => append(&mut partial, solution, count)?,
            // Another part may still be impossible.
            Err(Stop::Limit(limit)) => stopped = Some(limit),
            Err(error) => return Err(error),
        }
    }
    if let Some(limit) = stopped {
        return Err(Stop::Limit(limit));
    }
    // Any value will do for a variable that is left, and the equations give
    // the variables they were solved for.
    for variable in 0..count {
        if !partial.names.contains(&variable)
            && !equations.iter().any(|used| used.variable == variable)
        {
            partial.names.push(variable);
            partial.point.push(Coordinate::Rational(Rational::ZERO));
        }
    }
    for (variable, stage) in stages.into_iter().rev() {
        extend(&mut partial, variable, &stage, count, work)?;
    }
    Ok(Existence::Possible(Witness {
        order: partial.names,
        point: partial.point,
    }))
}

fn rational_witness(values: Vec<Rational>) -> Witness {
    let order = (0..values.len()).collect();
    let mut point = Point::new(values.len());
    for value in values {
        point.push(Coordinate::Rational(value));
    }
    Witness { order, point }
}

/// `names[old variable]` for polynomials in the coordinates of a partial
/// point, `next` being the coordinate after the last. Other variables go
/// behind, in order.
fn places(names: &[usize], count: usize) -> Result<Vec<usize>, Stop> {
    let mut order = names.to_vec();
    for variable in 0..count {
        if !names.contains(&variable) {
            order.push(variable);
        }
    }
    inverse(&order).ok_or(Stop::Limit(Limit::CertificateRejected))
}

/// Gives `variable` a value for which `formula` holds, which exists.
fn extend(
    partial: &mut Partial,
    variable: usize,
    formula: &Formula,
    count: usize,
    work: &Work<'_>,
) -> Result<(), Stop> {
    let mut names = partial.names.clone();
    names.push(variable);
    let renamed = formula.rename(&places(&names, count)?, count, work.run())?;
    let Some(value) = solve_fiber(&mut partial.point, &renamed, work)? else {
        return Err(Stop::Limit(Limit::CertificateRejected));
    };
    partial.point.push(value);
    partial.names = names;
    Ok(())
}

/// Puts the coordinates of a part, in its own variables, behind the others.
/// The parts share no variable.
fn append(partial: &mut Partial, part: Partial, count: usize) -> Result<(), Stop> {
    let start = partial.names.len();
    // Coordinate k of the part becomes coordinate start + k.
    let shift: Vec<usize> = (0..part.point.variable_count())
        .map(|k| start + k)
        .collect();
    for coordinate in part.point.coordinates() {
        partial.point.push(match coordinate {
            Coordinate::Rational(value) => Coordinate::Rational(value.clone()),
            Coordinate::Algebraic(found) => {
                let mut moved = found.clone();
                moved.polynomial = polynomial::rename(&found.polynomial, &shift, count)?;
                Coordinate::Algebraic(moved)
            }
        });
    }
    partial.names.extend(part.names);
    Ok(())
}

/// One conjunction whose variables hang together.
fn decide_part(formula: &Formula, count: usize, work: &Work<'_>) -> Result<PartAnswer, Stop> {
    if *formula == Formula::False {
        return Ok(PartAnswer::Impossible(Reason::Evident));
    }
    let system = linear::read(formula, count);
    match linear::decide(&system, work)? {
        LinearAnswer::Impossible(refutation) => {
            return Ok(PartAnswer::Impossible(Reason::Linear(refutation)));
        }
        LinearAnswer::Possible(values) if system.is_complete => {
            let names: Vec<usize> = (0..count).filter(|&v| formula.mentions(v)).collect();
            let mut point = Point::new(names.len());
            for &name in &names {
                point.push(Coordinate::Rational(values[name].clone()));
            }
            return Ok(PartAnswer::Possible(Partial { names, point }));
        }
        LinearAnswer::Possible(_) => {}
    }
    let used = (0..count).filter(|&v| formula.mentions(v)).count();
    let mut stopped = None;
    if used <= COVERING_VARIABLES {
        match by_covering(formula, count, work) {
            Err(Stop::Limit(limit)) => stopped = Some(limit),
            other => return other,
        }
    }
    match by_substitution(formula, count, work) {
        Ok(Some(answer)) => return Ok(answer),
        Ok(None) => {}
        Err(Stop::Limit(limit)) => stopped = Some(stopped.unwrap_or(limit)),
        Err(error) => return Err(error),
    }
    if used > COVERING_VARIABLES {
        match by_covering(formula, count, work) {
            Err(Stop::Limit(limit)) => stopped = Some(stopped.unwrap_or(limit)),
            other => return other,
        }
    }
    match by_decomposition(formula, count, work) {
        // Report the limit of the method that was meant for the question.
        Err(Stop::Limit(limit)) => Err(Stop::Limit(match stopped {
            None | Some(Limit::VanishingPolynomial) => limit,
            Some(first) => first,
        })),
        other => other,
    }
}

/// The variables of a formula in a good order for projection, and the formula
/// in them alone.
fn compact(
    formula: &Formula,
    count: usize,
    work: &Work<'_>,
) -> Result<(Vec<usize>, Formula), Stop> {
    let names = order::elimination_order(formula, count);
    let mut target = vec![0; count];
    for (place, &name) in names.iter().enumerate() {
        target[name] = place;
    }
    let renamed = formula.rename(&target, names.len(), work.run())?;
    Ok((names, renamed))
}

/// The point with zeros for the coordinates it doesn't have.
fn fill(point: Point, names: Vec<usize>) -> Partial {
    let mut point = point;
    while point.len() < names.len() {
        point.push(Coordinate::Rational(Rational::ZERO));
    }
    Partial { names, point }
}

fn by_covering(formula: &Formula, count: usize, work: &Work<'_>) -> Result<PartAnswer, Stop> {
    let own = Work::new(work.run(), work.limits());
    let (names, renamed) = compact(formula, count, &own)?;
    Ok(match covering::search(&renamed, names.len(), &own)? {
        CoveringAnswer::Possible(point) => PartAnswer::Possible(fill(point, names)),
        CoveringAnswer::Impossible(root) => {
            PartAnswer::Impossible(Reason::Covering { order: names, root })
        }
    })
}

fn by_decomposition(formula: &Formula, count: usize, work: &Work<'_>) -> Result<PartAnswer, Stop> {
    let own = Work::new(work.run(), work.limits());
    let (names, renamed) = compact(formula, count, &own)?;
    let open = renamed.is_open();
    let projection = Projection::new(names.len(), &renamed, open, 0, &own)?;
    let quantifiers = vec![Quantifier::Exists; names.len()];
    let mut decomposition = Decomposition {
        projection: &projection,
        formula: &renamed,
        free: 0,
        quantifiers: &quantifiers,
        open_cells_only: open,
        first_only: true,
        descending: false,
        cells: Vec::new(),
    };
    Ok(match decomposition.run(&own)? {
        (true, Some(point)) => PartAnswer::Possible(fill(point, names)),
        (true, None) => return Err(Stop::Limit(Limit::CertificateRejected)),
        (false, _) => PartAnswer::Impossible(Reason::Decomposition),
    })
}

/// Virtual substitution for as many variables as it takes, then whatever fits
/// the rest; `None` when no variable can be removed.
fn by_substitution(
    formula: &Formula,
    count: usize,
    work: &Work<'_>,
) -> Result<Option<PartAnswer>, Stop> {
    let own = Work::new(work.run(), work.limits());
    let mut stages: Vec<(usize, Formula)> = Vec::new();
    let mut rest = formula.clone();
    let mut stuck: Vec<usize> = Vec::new();
    while rest != Formula::True && rest != Formula::False {
        let candidates: Vec<usize> = order::substitution_order(&rest, count)
            .into_iter()
            .filter(|variable| !stuck.contains(variable))
            .collect();
        let Some(&variable) = candidates.first() else {
            break;
        };
        match substitution::eliminate_exists(&rest, variable, &own)? {
            Some(next) => {
                stages.push((variable, rest));
                rest = next;
                // A variable may become removable again.
                stuck.clear();
            }
            None => stuck.push(variable),
        }
    }
    if stages.is_empty() {
        return Ok(None);
    }
    let eliminated: Vec<usize> = stages.iter().map(|(variable, _)| *variable).collect();
    let inner = match &rest {
        Formula::False => PartAnswer::Impossible(Reason::Evident),
        Formula::True => PartAnswer::Possible(Partial {
            names: Vec::new(),
            point: Point::new(0),
        }),
        _ => match by_covering(&rest, count, work) {
            Err(Stop::Limit(_)) => by_decomposition(&rest, count, work)?,
            other => other?,
        },
    };
    Ok(Some(match inner {
        PartAnswer::Impossible(reason) => PartAnswer::Impossible(Reason::Substitution {
            eliminated,
            rest: Box::new(reason),
        }),
        PartAnswer::Possible(solution) => {
            let mut partial = Partial {
                names: Vec::new(),
                point: Point::new(count),
            };
            append(&mut partial, solution, count)?;
            // Variables that dropped out on the way need some value first.
            for variable in 0..count {
                if formula.mentions(variable)
                    && !partial.names.contains(&variable)
                    && !eliminated.contains(&variable)
                {
                    partial.names.push(variable);
                    partial.point.push(Coordinate::Rational(Rational::ZERO));
                }
            }
            for (variable, stage) in stages.into_iter().rev() {
                extend(&mut partial, variable, &stage, count, &own)?;
            }
            PartAnswer::Possible(shrink(partial)?)
        }
    }))
}

/// The same point in as many variables as it has coordinates.
fn shrink(partial: Partial) -> Result<Partial, Stop> {
    let size = partial.names.len();
    let mut point = Point::new(size);
    let names: Vec<usize> = (0..partial.point.variable_count()).collect();
    for coordinate in partial.point.coordinates() {
        point.push(match coordinate {
            Coordinate::Rational(value) => Coordinate::Rational(value.clone()),
            Coordinate::Algebraic(found) => {
                let mut moved = found.clone();
                moved.polynomial = polynomial::rename(&found.polynomial, &names, size)?;
                Coordinate::Algebraic(moved)
            }
        });
    }
    Ok(Partial {
        names: partial.names,
        point,
    })
}
