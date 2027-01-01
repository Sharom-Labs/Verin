//! Arguments of functions, known through their constant term.
//!
//! `exp(u)` is read off the constant term and the part of `u` that
//! vanishes. While the remainder of `u` is `O(t^e)` with `e ≤ 0`, neither is
//! known, and a pole may hide in it: the exponent `log(1 + sin(x))/x²` of
//! `(1 + sin(x))^(1/x²)` is only known as `O(1/x)` at first.
//! Such an argument is expanded further before the function is applied.

use verin_kernel::{Error, ErrorKind, Expr};

use super::expand::Expander;
use super::truncated::{Bound, Series};

/// How many orders past the bound the constant term is looked for.
const PROBE_LIMIT: i64 = 64;

/// The stop when an argument's constant term stays unknown.
pub(super) fn unknown_constant() -> Error {
    Error::new(
        ErrorKind::PrecisionNotReached,
        "series_expansion could not find the constant term of a function's argument: its terms cancel to high order",
    )
}

/// Whether the constant term, or a pole, of `u` is known.
pub(super) fn settled(u: &Series) -> bool {
    u.order > 0 || u.valuation().is_some()
}

impl Expander<'_, '_> {
    /// The series of `e` through its constant term, and through `bound` when
    /// that is further.
    pub(super) fn through_constant(&mut self, e: Expr, bound: Bound) -> Result<Series, Error> {
        let bound = bound.at_least_zero();
        let mut series = self.expand(e, bound)?;
        let mut extra = 1;
        while !settled(&series) {
            if extra > PROBE_LIMIT {
                return Err(unknown_constant());
            }
            series = self.expand(e, bound.plus_integer(extra))?;
            extra *= 2;
        }
        Ok(series)
    }

    /// `base^exponent = exp(exponent·log(base))` for an exponent with the
    /// variable in it.
    pub(super) fn variable_power(
        &mut self,
        base: Expr,
        exponent: Expr,
        bound: Bound,
    ) -> Result<Series, Error> {
        self.cite("Verin.Rules.seriesPowerAsExponential");
        let mut wanted = bound.at_least_zero();
        let mut extra = 1;
        loop {
            let logarithm = self.logarithm_of(base, wanted)?;
            let w = self.expand(exponent, wanted)?;
            let product = Series::multiply(&self.arithmetic, &w, &logarithm)?;
            if settled(&product) {
                return self.exponential(product, bound);
            }
            if extra > PROBE_LIMIT {
                return Err(unknown_constant());
            }
            wanted = bound.at_least_zero().plus_integer(extra);
            extra *= 2;
        }
    }
}
