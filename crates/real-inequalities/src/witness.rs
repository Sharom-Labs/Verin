//! Solutions and refutations, and their checks.

use verin_execution::Run;
use verin_polynomials::PolynomialError;

use crate::covering::{self, CoveringNode};
use crate::decide::{Outcome, settle};
use crate::formula::Formula;
use crate::limits::{Limits, Stop, Work};
use crate::linear::{self, LinearRefutation};
use crate::point::{Coordinate, Point};
use crate::reduction::{self, SolvedEquation};
use crate::substitution;

/// Real values for all variables.
///
/// Coordinate `k` belongs to variable `order()[k]`, and its polynomial is in
/// the coordinates up to `k`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    pub(crate) order: Vec<usize>,
    pub(crate) point: Point,
}

impl Witness {
    pub fn order(&self) -> &[usize] {
        &self.order
    }

    pub fn point(&self) -> &Point {
        &self.point
    }

    /// The value of `x_variable`.
    pub fn coordinate(&self, variable: usize) -> Option<&Coordinate> {
        let place = self.order.iter().position(|&name| name == variable)?;
        self.point.coordinates().get(place)
    }

    /// Whether the coordinates are well defined and `formula` holds there.
    pub fn check(
        &self,
        formula: &Formula,
        limits: &Limits,
        run: &Run,
    ) -> Result<Outcome<bool>, PolynomialError> {
        settle(self.verify(formula, &Work::new(run, limits)))
    }

    pub(crate) fn verify(&self, formula: &Formula, work: &Work<'_>) -> Result<bool, Stop> {
        let count = self.order.len();
        let Some(names) = inverse(&self.order) else {
            return Ok(false);
        };
        if self.point.variable_count() != count
            || self.point.len() != count
            || formula
                .atoms()
                .iter()
                .any(|atom| atom.polynomial().variable_count() != count)
            || !self.point.is_valid(work)?
        {
            return Ok(false);
        }
        let formula = formula.rename(&names, count, work.run())?;
        self.point.clone().satisfies(&formula, work)
    }
}

/// The place of each variable, when `order` lists each once.
pub(crate) fn inverse(order: &[usize]) -> Option<Vec<usize>> {
    let mut places = vec![usize::MAX; order.len()];
    for (place, &name) in order.iter().enumerate() {
        let entry = places.get_mut(name)?;
        if *entry != usize::MAX {
            return None;
        }
        *entry = place;
    }
    Some(places)
}

/// Why no real values satisfy a formula: equations are used up first, then
/// some parts of what is left contradict each other.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refutation {
    pub(crate) equations: Vec<SolvedEquation>,
    /// Which parts of the remaining conjunction; `None` for all.
    pub(crate) conjuncts: Option<Vec<usize>>,
    pub(crate) reason: Reason,
}

/// Why a conjunction fails everywhere.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reason {
    /// It asks for no possible sign of some polynomial; visible as it stands.
    Evident,
    /// Multipliers for its linear parts.
    Linear(LinearRefutation),
    /// A covering of the line by intervals, for the variables in this order.
    Covering {
        order: Vec<usize>,
        root: CoveringNode,
    },
    /// The formula left after test points were put in for these variables, in
    /// this order, fails.
    Substitution {
        eliminated: Vec<usize>,
        rest: Box<Reason>,
    },
    /// Every cell of a cylindrical decomposition was visited. There is no
    /// record to check.
    Decomposition,
}

/// What a check found out.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verification {
    Valid,
    /// The certificate doesn't show what it claims.
    Invalid,
    /// The method leaves nothing to check; the answer rests on its code.
    NotCheckable,
}

impl Refutation {
    pub fn reason(&self) -> &Reason {
        &self.reason
    }

    /// Checks the refutation against the formula in `count` variables that it
    /// is about.
    pub fn check(
        &self,
        formula: &Formula,
        count: usize,
        limits: &Limits,
        run: &Run,
    ) -> Result<Outcome<Verification>, PolynomialError> {
        settle(self.verify(formula, count, &Work::new(run, limits)))
    }

    pub(crate) fn verify(
        &self,
        formula: &Formula,
        count: usize,
        work: &Work<'_>,
    ) -> Result<Verification, Stop> {
        let mut formula = formula.clone();
        for equation in &self.equations {
            match reduction::use_equation(&formula, equation, work.run())? {
                Some(next) => formula = next,
                None => return Ok(Verification::Invalid),
            }
        }
        if let Some(conjuncts) = &self.conjuncts {
            match reduction::select(&formula, conjuncts) {
                Some(part) => formula = part,
                None => return Ok(Verification::Invalid),
            }
        }
        self.reason.verify(&formula, count, work)
    }
}

impl Reason {
    pub(crate) fn verify(
        &self,
        formula: &Formula,
        count: usize,
        work: &Work<'_>,
    ) -> Result<Verification, Stop> {
        let valid = match self {
            Reason::Evident => *formula == Formula::False,
            Reason::Linear(refutation) => {
                linear::read(formula, count).check(refutation, work.run())?
            }
            Reason::Covering { order, root } => {
                // Variables that don't occur may be missing from the order.
                let mut names = vec![0; count];
                let mut listed = vec![false; count];
                for (place, &name) in order.iter().enumerate() {
                    if name >= count || listed[name] {
                        return Ok(Verification::Invalid);
                    }
                    listed[name] = true;
                    names[name] = place;
                }
                if (0..count).any(|name| !listed[name] && formula.mentions(name)) {
                    return Ok(Verification::Invalid);
                }
                let formula = formula.rename(&names, order.len(), work.run())?;
                covering::replay(root, &formula, order.len(), work)?
            }
            Reason::Substitution { eliminated, rest } => {
                let mut formula = formula.clone();
                for &variable in eliminated {
                    if variable >= count {
                        return Ok(Verification::Invalid);
                    }
                    match substitution::eliminate_exists(&formula, variable, work)? {
                        Some(next) => formula = next,
                        None => return Ok(Verification::Invalid),
                    }
                }
                return rest.verify(&formula, count, work);
            }
            Reason::Decomposition => return Ok(Verification::NotCheckable),
        };
        Ok(if valid {
            Verification::Valid
        } else {
            Verification::Invalid
        })
    }
}
