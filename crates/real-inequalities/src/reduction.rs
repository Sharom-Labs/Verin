//! Making a question smaller: equations solved for a variable, and parts
//! that share no variable.

use verin_arithmetic::Integer;
use verin_execution::Run;

use crate::formula::Formula;
use crate::limits::Stop;
use crate::polynomial::{self, Polynomial};
use crate::sign_set::SignSet;

/// An equation `factor * x_variable + rest = 0`, one part of a conjunction,
/// with a positive integer `factor` and `rest` free of the variable. Solving
/// it excludes nothing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SolvedEquation {
    /// Which part of the conjunction it is.
    pub(crate) conjunct: usize,
    pub(crate) variable: usize,
}

/// `(factor, rest)` of the equation, when that part is one.
pub(crate) fn solved_form(
    formula: &Formula,
    equation: &SolvedEquation,
) -> Result<Option<(Integer, Polynomial)>, Stop> {
    let parts = formula.conjuncts();
    let Some(Formula::Atom(atom)) = parts.get(equation.conjunct) else {
        return Ok(None);
    };
    let p = atom.polynomial();
    if atom.signs() != SignSet::ZERO
        || equation.variable >= p.variable_count()
        || polynomial::degree_in(p, equation.variable) != 1
    {
        return Ok(None);
    }
    let leading = polynomial::leading_in(p, equation.variable)?;
    let Some(factor) = polynomial::constant_value(&leading) else {
        return Ok(None);
    };
    let rest = polynomial::without_leading(p, equation.variable)?;
    Ok(Some(if factor.is_negative() {
        (factor.negate(), rest.negate())
    } else {
        (factor, rest)
    }))
}

/// The first equation that gives a variable, preferring short ones.
pub(crate) fn find_equation(formula: &Formula) -> Result<Option<SolvedEquation>, Stop> {
    let mut best: Option<(usize, SolvedEquation)> = None;
    for (conjunct, part) in formula.conjuncts().iter().enumerate() {
        let Formula::Atom(atom) = part else { continue };
        let size = atom.polynomial().terms().len();
        if atom.signs() != SignSet::ZERO || best.as_ref().is_some_and(|(least, _)| *least <= size) {
            continue;
        }
        for variable in polynomial::used_variables(atom.polynomial()) {
            let equation = SolvedEquation { conjunct, variable };
            if solved_form(formula, &equation)?.is_some() {
                best = Some((size, equation));
                break;
            }
        }
    }
    Ok(best.map(|(_, equation)| equation))
}

/// The other parts with the variable replaced by `-rest / factor`; `None` when
/// the equation isn't there. Points of the new formula correspond to points
/// of the old one, one to one.
pub(crate) fn use_equation(
    formula: &Formula,
    equation: &SolvedEquation,
    run: &Run,
) -> Result<Option<Formula>, Stop> {
    let Some((factor, rest)) = solved_form(formula, equation)? else {
        return Ok(None);
    };
    let count = rest.variable_count();
    let numerator = rest.negate();
    let denominator = polynomial::constant(count, factor);
    let mut parts = formula.conjuncts();
    parts.remove(equation.conjunct);
    Formula::all(parts)
        .map_atoms(&mut |atom| {
            // The factor is positive, so clearing it keeps every sign.
            let (p, _) = polynomial::substitute_fraction(
                atom.polynomial(),
                equation.variable,
                &numerator,
                &denominator,
                run,
            )?;
            Ok(Formula::sign(&p, atom.signs(), run)?)
        })
        .map(Some)
}

/// The parts of a conjunction grouped so that different groups share no
/// variable. Indices into the conjunction.
pub(crate) fn components(formula: &Formula, count: usize) -> Vec<Vec<usize>> {
    let parts = formula.conjuncts();
    let uses: Vec<Vec<bool>> = parts
        .iter()
        .map(|part| (0..count).map(|variable| part.mentions(variable)).collect())
        .collect();
    let mut groups: Vec<(Vec<usize>, Vec<bool>)> = Vec::new();
    for (index, used) in uses.into_iter().enumerate() {
        let mut group = (vec![index], used);
        let mut rest = Vec::with_capacity(groups.len());
        for other in groups {
            if other.1.iter().zip(&group.1).any(|(a, b)| *a && *b) {
                group.0.extend(other.0);
                for (mine, theirs) in group.1.iter_mut().zip(other.1) {
                    *mine |= theirs;
                }
            } else {
                rest.push(other);
            }
        }
        rest.push(group);
        groups = rest;
    }
    groups
        .into_iter()
        .map(|(mut indices, _)| {
            indices.sort_unstable();
            indices
        })
        .collect()
}

/// The conjunction of the chosen parts; `None` for an index out of range.
pub(crate) fn select(formula: &Formula, indices: &[usize]) -> Option<Formula> {
    let parts = formula.conjuncts();
    let chosen: Option<Vec<Formula>> = indices
        .iter()
        .map(|&index| parts.get(index).cloned())
        .collect();
    chosen.map(Formula::all)
}
