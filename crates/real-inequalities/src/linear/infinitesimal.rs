//! Numbers `a + b ε` with a positive infinitesimal `ε`.

use std::cmp::Ordering;

use verin_arithmetic::Rational;
use verin_execution::{Interrupt, Run};

/// `standard + infinitesimal * ε`, ordered lexicographically.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Extended {
    pub(crate) standard: Rational,
    pub(crate) infinitesimal: Rational,
}

impl Extended {
    pub(crate) const ZERO: Extended = Extended {
        standard: Rational::ZERO,
        infinitesimal: Rational::ZERO,
    };

    pub(crate) fn new(standard: Rational, infinitesimal: Rational) -> Extended {
        Extended {
            standard,
            infinitesimal,
        }
    }

    pub(crate) fn add_scaled(
        &self,
        factor: &Rational,
        other: &Extended,
        run: &Run,
    ) -> Result<Extended, Interrupt> {
        Ok(Extended {
            standard: self
                .standard
                .add(&other.standard.multiply(factor, run)?, run)?,
            infinitesimal: self
                .infinitesimal
                .add(&other.infinitesimal.multiply(factor, run)?, run)?,
        })
    }

    pub(crate) fn subtract(&self, other: &Extended, run: &Run) -> Result<Extended, Interrupt> {
        Ok(Extended {
            standard: self.standard.subtract(&other.standard, run)?,
            infinitesimal: self.infinitesimal.subtract(&other.infinitesimal, run)?,
        })
    }

    pub(crate) fn scale(&self, factor: &Rational, run: &Run) -> Result<Extended, Interrupt> {
        Extended::ZERO.add_scaled(factor, self, run)
    }

    pub(crate) fn compare(&self, other: &Extended) -> Ordering {
        self.standard
            .cmp(&other.standard)
            .then_with(|| self.infinitesimal.cmp(&other.infinitesimal))
    }
}
