//! Conditions on rational functions, which are defined only where their
//! denominators aren't zero.

use verin_execution::Run;
use verin_polynomials::PolynomialError;

use crate::counted;
use crate::formula::Formula;
use crate::limits::{Limits, Stop, Work};
use crate::polynomial::{ORDER, Polynomial};
use crate::sign_set::SignSet;

/// Where a condition has a meaning, and where it holds.
///
/// `holds` is false wherever `defined` is, so "sometimes" asks for a solution
/// of `holds`, and "always" either for all points, or, as the design of
/// conditions wants it, for all points where the condition is defined: that
/// `defined` implies `holds`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    pub defined: Formula,
    pub holds: Formula,
}

impl Statement {
    /// The sign of `numerator / denominator` lies in `signs`.
    pub fn sign_of_fraction(
        numerator: &Polynomial,
        denominator: &Polynomial,
        signs: SignSet,
        run: &Run,
    ) -> Result<Statement, PolynomialError> {
        let numerator = numerator.with_order(ORDER);
        let denominator = denominator.with_order(ORDER);
        let defined = Formula::sign(&denominator, SignSet::NONZERO, run)?;
        let sign = if signs == SignSet::ZERO || signs == SignSet::NONZERO {
            Formula::sign(&numerator, signs, run)?
        } else {
            let work = Work::new(run, &Limits::default());
            let product = match counted::multiply(&numerator, &denominator, &work) {
                Ok(product) => product,
                Err(Stop::Error(error)) => return Err(error),
                Err(Stop::Limit(_)) => return Err(PolynomialError::Undecided),
            };
            Formula::sign(&product, signs, run)?
        };
        Ok(Statement {
            holds: Formula::all(vec![defined.clone(), sign]),
            defined,
        })
    }

    /// Both hold; defined where both are.
    pub fn and(&self, other: &Statement) -> Statement {
        let defined = Formula::all(vec![self.defined.clone(), other.defined.clone()]);
        Statement {
            holds: Formula::all(vec![self.holds.clone(), other.holds.clone()]),
            defined,
        }
    }

    /// One holds or both do; defined where both are, so a pole of one part is
    /// not hidden by the other.
    pub fn or(&self, other: &Statement) -> Statement {
        let defined = Formula::all(vec![self.defined.clone(), other.defined.clone()]);
        Statement {
            holds: Formula::all(vec![
                defined.clone(),
                Formula::any(vec![self.holds.clone(), other.holds.clone()]),
            ]),
            defined,
        }
    }

    pub fn negate(&self) -> Statement {
        Statement {
            holds: Formula::all(vec![self.defined.clone(), self.holds.negate()]),
            defined: self.defined.clone(),
        }
    }

    /// The formula whose truth everywhere means that the condition holds
    /// wherever it is defined.
    pub fn holds_where_defined(&self) -> Formula {
        Formula::any(vec![self.defined.negate(), self.holds.clone()])
    }
}
