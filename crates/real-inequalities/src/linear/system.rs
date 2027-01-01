//! Conjunctions of linear conditions, including `!=`.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

use super::certificate::{FarkasCertificate, LinearConstraint, LinearRelation};
use super::form::LinearForm;
use super::simplex::{self, SimplexAnswer};
use crate::formula::{Atom, Formula};
use crate::limits::{Stop, Work};
use crate::sign_set::SignSet;

/// The linear conditions among the parts of a conjunction.
#[derive(Clone, Debug)]
pub(crate) struct LinearSystem {
    pub(crate) count: usize,
    pub(crate) constraints: Vec<LinearConstraint>,
    /// Forms that must not be zero.
    pub(crate) nonzero: Vec<LinearForm>,
    /// Whether nothing was left out.
    pub(crate) is_complete: bool,
}

/// Reads the linear parts of a conjunction, in order; the others are left out.
pub(crate) fn read(formula: &Formula, count: usize) -> LinearSystem {
    let mut system = LinearSystem {
        count,
        constraints: Vec::new(),
        nonzero: Vec::new(),
        is_complete: true,
    };
    for part in formula.conjuncts() {
        match &part {
            Formula::Atom(atom) => match constraint(atom) {
                Some(Ok(constraint)) => system.constraints.push(constraint),
                Some(Err(form)) => system.nonzero.push(form),
                None => system.is_complete = false,
            },
            _ => system.is_complete = false,
        }
    }
    system
}

/// A linear atom as a constraint, or as a form that must not be zero.
fn constraint(atom: &Atom) -> Option<Result<LinearConstraint, LinearForm>> {
    let form = LinearForm::read(atom.polynomial())?;
    let signs = atom.signs();
    let (form, relation) = if signs == SignSet::ZERO {
        (form, LinearRelation::Zero)
    } else if signs == SignSet::NONNEGATIVE {
        (form, LinearRelation::NonNegative)
    } else if signs == SignSet::POSITIVE {
        (form, LinearRelation::Positive)
    } else if signs == SignSet::NONPOSITIVE {
        (form.negate(), LinearRelation::NonNegative)
    } else if signs == SignSet::NEGATIVE {
        (form.negate(), LinearRelation::Positive)
    } else {
        return Some(Err(form));
    };
    Some(Ok(LinearConstraint { form, relation }))
}

/// Why a conjunction of linear conditions has no solution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinearRefutation {
    /// The inequalities and equations alone contradict each other.
    Direct(FarkasCertificate),
    /// They force the form with this number among the `!=` conditions to be
    /// zero: adding "form > 0" or "form < 0" at the end contradicts.
    ForcedZero {
        index: usize,
        positive: FarkasCertificate,
        negative: FarkasCertificate,
    },
}

pub(crate) enum LinearAnswer {
    Possible(Vec<Rational>),
    Impossible(LinearRefutation),
}

fn with_strict(constraints: &[LinearConstraint], form: LinearForm) -> Vec<LinearConstraint> {
    let mut extended = constraints.to_vec();
    extended.push(LinearConstraint {
        form,
        relation: LinearRelation::Positive,
    });
    extended
}

/// Decides the conjunction. A convex set that lies in no single one of
/// finitely many hyperplanes does not lie in their union, so each `!=` is
/// tested alone, and the points found are joined afterwards.
pub(crate) fn decide(system: &LinearSystem, work: &Work<'_>) -> Result<LinearAnswer, Stop> {
    let run = work.run();
    let mut point = match simplex::solve(system.count, &system.constraints, work)? {
        SimplexAnswer::Possible(point) => point,
        SimplexAnswer::Impossible(certificate) => {
            return Ok(LinearAnswer::Impossible(LinearRefutation::Direct(
                certificate,
            )));
        }
    };
    for (index, form) in system.nonzero.iter().enumerate() {
        if form.evaluate(&point, run)?.signum() != 0 {
            continue;
        }
        let above = with_strict(&system.constraints, form.clone());
        let other = match simplex::solve(system.count, &above, work)? {
            SimplexAnswer::Possible(other) => other,
            SimplexAnswer::Impossible(positive) => {
                let under = with_strict(&system.constraints, form.negate());
                match simplex::solve(system.count, &under, work)? {
                    SimplexAnswer::Possible(other) => other,
                    SimplexAnswer::Impossible(negative) => {
                        return Ok(LinearAnswer::Impossible(LinearRefutation::ForcedZero {
                            index,
                            positive,
                            negative,
                        }));
                    }
                }
            }
        };
        point = join(&point, &other, &system.nonzero[..=index], run)?;
    }
    Ok(LinearAnswer::Possible(point))
}

/// A point on the open segment between two points where no form vanishes that
/// is nonzero at one of the ends. Each form excludes at most one point of the
/// segment, so one of the first `forms + 1` candidates does.
fn join(
    left: &[Rational],
    right: &[Rational],
    forms: &[LinearForm],
    run: &Run,
) -> Result<Vec<Rational>, Stop> {
    let mut candidate = left.to_vec();
    for denominator in 2..=forms.len() as u64 + 2 {
        let weight = Rational::new(Integer::ONE, Integer::from_u64(denominator), run)?;
        candidate.clear();
        for (a, b) in left.iter().zip(right) {
            candidate.push(a.add(&b.subtract(a, run)?.multiply(&weight, run)?, run)?);
        }
        let mut good = true;
        for form in forms {
            good &= form.evaluate(&candidate, run)?.signum() != 0;
        }
        if good {
            break;
        }
    }
    Ok(candidate)
}

impl LinearSystem {
    /// Whether `refutation` shows that nothing satisfies the system. It may
    /// have been read from a larger conjunction.
    pub(crate) fn check(&self, refutation: &LinearRefutation, run: &Run) -> Result<bool, Stop> {
        Ok(match refutation {
            LinearRefutation::Direct(certificate) => certificate.check(&self.constraints, run)?,
            LinearRefutation::ForcedZero {
                index,
                positive,
                negative,
            } => {
                let Some(form) = self.nonzero.get(*index) else {
                    return Ok(false);
                };
                positive.check(&with_strict(&self.constraints, form.clone()), run)?
                    && negative.check(&with_strict(&self.constraints, form.negate()), run)?
            }
        })
    }
}
