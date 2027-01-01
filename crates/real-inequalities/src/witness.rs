//! Solutions and refutations, and their checks.

use verin_arithmetic::Rational;
use verin_execution::Run;
use verin_polynomials::PolynomialError;

use crate::counted;
use crate::covering::{self, CoveringNode};
use crate::decide::{Outcome, settle};
use crate::formula::Formula;
use crate::limits::{Limits, Stop, Work};
use crate::linear::{self, LinearRefutation};
use crate::point::{Coordinate, Point};
use crate::polynomial::Polynomial;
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
    ///
    /// Rational points are put into the polynomials term by term, by code of
    /// its own. At algebraic coordinates the signs that aren't zero come from
    /// rational enclosures, and the zeros from the same greatest common
    /// divisors that the search used.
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
        let values: Option<Vec<&Rational>> = names
            .iter()
            .map(|&place| match &self.point.coordinates()[place] {
                Coordinate::Rational(value) => Some(value),
                Coordinate::Algebraic(_) => None,
            })
            .collect();
        if let Some(values) = values {
            let truth = formula.truth(&mut |atom| {
                work.run().check()?;
                Ok(Some(value_at(atom.polynomial(), &values, work)?.signum()))
            })?;
            return Ok(truth == Some(true));
        }
        let formula = formula.rename(&names, count, work.run())?;
        self.point.clone().satisfies(&formula, work)
    }
}

/// The value at a rational point, straight from the terms.
fn value_at(p: &Polynomial, point: &[&Rational], work: &Work<'_>) -> Result<Rational, Stop> {
    let run = work.run();
    counted::count_enclosure(
        p,
        point
            .iter()
            .map(|value| value.numerator().bit_length() + value.denominator().bit_length()),
        work,
    )?;
    let mut sum = Rational::ZERO;
    for (monomial, coefficient) in p.terms() {
        let mut term = Rational::from_integer(coefficient.clone());
        for (value, &exponent) in point.iter().zip(monomial.exponents()) {
            if exponent > 0 {
                term = term.multiply(&value.power(i64::from(exponent), run)?, run)?;
            }
        }
        sum = sum.add(&term, run)?;
    }
    Ok(sum)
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
    /// By code that shares nothing with the search but the arithmetic.
    Valid,
    /// The record was worked through again without a search and holds, but by
    /// the same resultants, factors, roots, and substitutions that the search
    /// used. A fault in those would go unseen, so this is no proof.
    Repeated,
    /// The certificate doesn't show what it claims.
    Invalid,
    /// The method leaves nothing to check; the answer rests on its code.
    NotCheckable,
}

impl Verification {
    fn at_most_repeated(self) -> Verification {
        match self {
            Verification::Valid => Verification::Repeated,
            other => other,
        }
    }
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
            match reduction::use_equation(&formula, equation, work)? {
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
        let found = self.reason.verify(&formula, count, work)?;
        Ok(if self.equations.is_empty() {
            found
        } else {
            found.at_most_repeated()
        })
    }
}

impl Reason {
    pub(crate) fn verify(
        &self,
        formula: &Formula,
        count: usize,
        work: &Work<'_>,
    ) -> Result<Verification, Stop> {
        let (valid, when_valid) = match self {
            Reason::Evident => (*formula == Formula::False, Verification::Valid),
            Reason::Linear(refutation) => {
                let system = linear::read(formula, count);
                (system.check(refutation, work.run())?, Verification::Valid)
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
                let holds = covering::replay(root, &formula, order.len(), work)?;
                (holds, Verification::Repeated)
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
                return Ok(rest.verify(&formula, count, work)?.at_most_repeated());
            }
            Reason::Decomposition => return Ok(Verification::NotCheckable),
        };
        Ok(if valid {
            when_valid
        } else {
            Verification::Invalid
        })
    }
}
