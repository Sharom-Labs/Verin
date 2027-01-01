//! Quantifier-free formulas: sign conditions on polynomials joined by "and"
//! and "or". Negation is pushed to the sign conditions.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_polynomials::PolynomialError;

use crate::limits::{Limits, Stop, Work};
use crate::polynomial::{self, ORDER, Polynomial};
use crate::sign_set::SignSet;

/// "The sign of `polynomial` lies in `signs`".
///
/// The polynomial is primitive with a positive leading coefficient, and not
/// constant, and `signs` is neither empty nor everything.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Atom {
    polynomial: Polynomial,
    signs: SignSet,
}

impl Atom {
    pub fn polynomial(&self) -> &Polynomial {
        &self.polynomial
    }

    pub fn signs(&self) -> SignSet {
        self.signs
    }

    /// The same polynomial with other signs.
    pub(crate) fn with_signs(&self, signs: SignSet) -> Formula {
        sign_condition(self.polynomial.clone(), signs)
    }
}

/// A condition on the real variables `x_0, x_1, ...`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Formula {
    True,
    False,
    Atom(Atom),
    /// Every part holds.
    All(Vec<Formula>),
    /// At least one part holds.
    Any(Vec<Formula>),
}

impl Formula {
    /// The condition that the sign of `p` lies in `signs`.
    pub fn sign(p: &Polynomial, signs: SignSet, run: &Run) -> Result<Formula, PolynomialError> {
        let p = if p.order() == ORDER {
            p.clone()
        } else {
            p.with_order(ORDER)
        };
        if let Some(value) = polynomial::constant_value(&p) {
            return Ok(Formula::from_bool(signs.contains(value.signum())));
        }
        let mut p = polynomial::primitive(&p, run)?;
        let mut signs = signs;
        if p.leading_term().is_some_and(|(_, c)| c.is_negative()) {
            p = p.negate();
            signs = signs.reflect();
        }
        Ok(sign_condition(p, signs))
    }

    pub fn from_bool(value: bool) -> Formula {
        if value { Formula::True } else { Formula::False }
    }

    /// The conjunction, flattened, with conditions on one polynomial joined.
    pub fn all(parts: Vec<Formula>) -> Formula {
        Formula::join(parts, true)
    }

    /// The disjunction, flattened, with conditions on one polynomial joined.
    pub fn any(parts: Vec<Formula>) -> Formula {
        Formula::join(parts, false)
    }

    fn join(parts: Vec<Formula>, conjunction: bool) -> Formula {
        // `absorbing` decides the whole; the other constant drops out.
        let absorbing = Formula::from_bool(!conjunction);
        let neutral = Formula::from_bool(conjunction);
        let mut flat: Vec<Formula> = Vec::new();
        let mut pending: Vec<Formula> = parts.into_iter().rev().collect();
        while let Some(part) = pending.pop() {
            if part == absorbing {
                return absorbing;
            }
            if part == neutral {
                continue;
            }
            match part {
                Formula::All(inner) if conjunction => pending.extend(inner.into_iter().rev()),
                Formula::Any(inner) if !conjunction => pending.extend(inner.into_iter().rev()),
                Formula::Atom(atom) => {
                    let same = flat.iter().position(
                        |old| matches!(old, Formula::Atom(a) if a.polynomial == atom.polynomial),
                    );
                    let Some(index) = same else {
                        flat.push(Formula::Atom(atom));
                        continue;
                    };
                    let Formula::Atom(old) = &flat[index] else {
                        continue;
                    };
                    let signs = if conjunction {
                        old.signs.intersection(atom.signs)
                    } else {
                        old.signs.union(atom.signs)
                    };
                    let joined = atom.with_signs(signs);
                    if joined == absorbing {
                        return absorbing;
                    }
                    flat[index] = joined;
                }
                other => {
                    if !flat.contains(&other) {
                        flat.push(other);
                    }
                }
            }
        }
        match flat.len() {
            0 => neutral,
            1 => flat.remove(0),
            _ if conjunction => Formula::All(flat),
            _ => Formula::Any(flat),
        }
    }

    /// The condition that holds exactly where this one fails.
    pub fn negate(&self) -> Formula {
        match self {
            Formula::True => Formula::False,
            Formula::False => Formula::True,
            Formula::Atom(atom) => atom.with_signs(atom.signs.complement()),
            Formula::All(parts) => Formula::any(parts.iter().map(Formula::negate).collect()),
            Formula::Any(parts) => Formula::all(parts.iter().map(Formula::negate).collect()),
        }
    }

    /// The sign conditions, each polynomial with the signs asked of it;
    /// repeated ones are listed again.
    pub fn atoms(&self) -> Vec<&Atom> {
        let mut found = Vec::new();
        self.collect_atoms(&mut found);
        found
    }

    fn collect_atoms<'a>(&'a self, found: &mut Vec<&'a Atom>) {
        match self {
            Formula::True | Formula::False => {}
            Formula::Atom(atom) => found.push(atom),
            Formula::All(parts) | Formula::Any(parts) => {
                for part in parts {
                    part.collect_atoms(found);
                }
            }
        }
    }

    /// Whether the formula holds at a rational point, one value per variable.
    pub fn holds_at(&self, point: &[Rational], run: &Run) -> Result<bool, PolynomialError> {
        let work = Work::new(run, &Limits::default());
        let value = self.truth(&mut |atom| {
            let p = &atom.polynomial;
            if p.variable_count() != point.len() {
                return Err(Stop::Error(PolynomialError::DifferentRings));
            }
            let mut p = p.clone();
            for (variable, coordinate) in point.iter().enumerate() {
                p = polynomial::substitute_rational(&p, variable, coordinate, &work)?;
            }
            Ok(polynomial::constant_value(&p).map(|constant| constant.signum()))
        });
        match value {
            Ok(truth) => Ok(truth == Some(true)),
            Err(Stop::Error(error)) => Err(error),
            Err(Stop::Limit(_)) => Err(PolynomialError::Undecided),
        }
    }

    pub fn mentions(&self, variable: usize) -> bool {
        self.atoms()
            .iter()
            .any(|atom| polynomial::degree_in(&atom.polynomial, variable) > 0)
    }

    /// The parts of a conjunction; the formula itself when it is none.
    pub(crate) fn conjuncts(&self) -> Vec<Formula> {
        match self {
            Formula::True => Vec::new(),
            Formula::All(parts) => parts.clone(),
            other => vec![other.clone()],
        }
    }

    /// The truth value when some signs may be unknown: `None` when the known
    /// ones don't settle it.
    pub(crate) fn truth(
        &self,
        sign: &mut dyn FnMut(&Atom) -> Result<Option<i32>, Stop>,
    ) -> Result<Option<bool>, Stop> {
        match self {
            Formula::True => Ok(Some(true)),
            Formula::False => Ok(Some(false)),
            Formula::Atom(atom) => Ok(sign(atom)?.map(|value| atom.signs.contains(value))),
            Formula::All(parts) | Formula::Any(parts) => {
                let conjunction = matches!(self, Formula::All(_));
                let mut settled = true;
                for part in parts {
                    match part.truth(sign)? {
                        Some(value) if value != conjunction => return Ok(Some(value)),
                        Some(_) => {}
                        None => settled = false,
                    }
                }
                Ok(settled.then_some(conjunction))
            }
        }
    }

    /// The formula with every atom replaced.
    pub(crate) fn map_atoms(
        &self,
        replace: &mut dyn FnMut(&Atom) -> Result<Formula, Stop>,
    ) -> Result<Formula, Stop> {
        Ok(match self {
            Formula::True => Formula::True,
            Formula::False => Formula::False,
            Formula::Atom(atom) => replace(atom)?,
            Formula::All(parts) => {
                let mut new = Vec::with_capacity(parts.len());
                for part in parts {
                    let part = part.map_atoms(replace)?;
                    if part == Formula::False {
                        return Ok(Formula::False);
                    }
                    new.push(part);
                }
                Formula::all(new)
            }
            Formula::Any(parts) => {
                let mut new = Vec::with_capacity(parts.len());
                for part in parts {
                    let part = part.map_atoms(replace)?;
                    if part == Formula::True {
                        return Ok(Formula::True);
                    }
                    new.push(part);
                }
                Formula::any(new)
            }
        })
    }

    /// Old variable `i` becomes `names[i]` of `count` variables.
    pub(crate) fn rename(&self, names: &[usize], count: usize, run: &Run) -> Result<Formula, Stop> {
        self.map_atoms(&mut |atom| {
            let p = polynomial::rename(&atom.polynomial, names, count)?;
            Ok(Formula::sign(&p, atom.signs, run)?)
        })
    }

    /// Whether the set described is open because every atom is.
    pub(crate) fn is_open(&self) -> bool {
        self.atoms().iter().all(|atom| atom.signs.is_open())
    }
}

/// The condition on a primitive, nonconstant polynomial with a positive
/// leading coefficient, in one spelling: `p <= 0` is `p = 0` when `p` is
/// evidently never negative.
fn sign_condition(polynomial: Polynomial, signs: SignSet) -> Formula {
    let possible = evident_signs(&polynomial);
    let signs = signs.intersection(possible);
    if signs == SignSet::NONE {
        Formula::False
    } else if signs == possible {
        Formula::True
    } else {
        Formula::Atom(Atom { polynomial, signs })
    }
}

/// The signs not excluded at sight: a polynomial whose monomials are all
/// squares with positive coefficients is never negative, and positive when
/// it has a constant term.
fn evident_signs(p: &Polynomial) -> SignSet {
    let squares = p.terms().iter().all(|(monomial, coefficient)| {
        *coefficient > Integer::ZERO && monomial.exponents().iter().all(|e| e % 2 == 0)
    });
    if !squares {
        return SignSet::ALL;
    }
    match p.terms().last() {
        Some((monomial, _)) if monomial.total_degree() == 0 => SignSet::POSITIVE,
        _ => SignSet::NONNEGATIVE,
    }
}
