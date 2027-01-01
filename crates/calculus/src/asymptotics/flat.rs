//! The expansion of a germ in the whole scale: its terms in the order of
//! their growth, and its leading term.

use verin_kernel::{Expr, Rational};

use super::constants::{self, Zero, whole};
use super::engine::Engine;
use super::scale::Monomial;
use crate::limit::outcome::{Stop, soften};
use crate::series::requirements::not_zero;

/// One term `coefficient·monomial`.
#[derive(Clone, Debug)]
pub(crate) struct Term {
    pub(crate) coefficient: Expr,
    pub(crate) monomial: Monomial,
}

/// The first terms of an expansion, from the largest down.
#[derive(Clone, Debug, Default)]
pub(crate) struct Flat {
    pub(crate) terms: Vec<Term>,
    /// Whether the terms are all there are.
    pub(crate) exact: bool,
}

/// How the coefficients are read.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Coefficients {
    /// Each is proved nonzero, where the conditions hold: for a leading term.
    Nonzero,
    /// One that can't be told from zero stays: a sum with a zero term in it
    /// is still a true expansion.
    AsTheyAre,
}

/// Exponent windows tried, each twice as wide as the one before.
const WINDOWS: u32 = 7;

impl Engine<'_, '_> {
    /// The leading term of `e`, or `None` for a germ that is exactly zero.
    pub(crate) fn leading(&mut self, e: Expr) -> Result<Option<Term>, Stop> {
        Ok(self
            .flat(e, 1, Coefficients::Nonzero)?
            .terms
            .into_iter()
            .next())
    }

    /// The term that decides the limit of `e`: proved nonzero only where it
    /// tends to an infinity. A coefficient of a bounded term may vanish, and
    /// the limit is the same, so nothing is asked of its parameters. `None`
    /// for a germ that is exactly zero.
    pub(crate) fn dominant(&mut self, e: Expr) -> Result<Option<Term>, Stop> {
        if let Some(flat) = soften(self.flat(e, 1, Coefficients::AsTheyAre))? {
            let exact = flat.exact;
            match flat.terms.into_iter().next() {
                Some(term) if term.monomial.growth() <= 0 => return Ok(Some(term)),
                None if exact => return Ok(None),
                _ => {}
            }
        }
        self.leading(e)
    }

    /// Whether `e` is nonzero near `+∞`; `false` only when it is zero.
    pub(crate) fn is_nonzero_germ(&mut self, e: Expr) -> Result<bool, Stop> {
        Ok(self.leading(e)?.is_some())
    }

    /// The first `count` terms of `e`. Fewer, without [`Flat::exact`], when
    /// the later ones could not be reached.
    pub(crate) fn flat(
        &mut self,
        e: Expr,
        count: usize,
        coefficients: Coefficients,
    ) -> Result<Flat, Stop> {
        let ctx = self.ctx;
        let Some(position) = self.fastest(e)? else {
            return self.flat_constant(e, coefficients);
        };
        let element = self.scale.elements[position].symbol;
        let run = ctx.run();
        let mut floor = whole(-2);
        let mut best = Flat::default();
        for window in 0..WINDOWS {
            let level = match self.expand(e, position, &floor) {
                Ok(level) => level,
                // A smaller window gave these already.
                Err(Stop::Undecided) if !best.terms.is_empty() => return Ok(best),
                Err(stop) => return Err(stop),
            };
            let mut terms = Vec::new();
            for (exponent, coefficient) in &level.terms {
                let inner = match self.flat(*coefficient, count - terms.len(), coefficients) {
                    Ok(inner) => inner,
                    // What was found before stays true.
                    Err(Stop::Undecided) if !terms.is_empty() => {
                        return Ok(Flat {
                            terms,
                            exact: false,
                        });
                    }
                    Err(stop) => return Err(stop),
                };
                let exact = inner.exact;
                terms.extend(inner.terms.into_iter().map(|term| Term {
                    coefficient: term.coefficient,
                    monomial: term.monomial.times_faster(element, exponent),
                }));
                if terms.len() >= count || !exact {
                    return Ok(Flat {
                        terms,
                        exact: false,
                    });
                }
            }
            if level.cut.is_none() {
                return Ok(Flat { terms, exact: true });
            }
            if terms.is_empty() && window == 1 && constants::formally_zero(ctx, e)? {
                return Ok(Flat { terms, exact: true });
            }
            best.terms = terms;
            floor = floor
                .add(&floor.clone().max(whole(-64)), run)
                .map_err(verin_kernel::Error::from)?;
        }
        if best.terms.is_empty() {
            return self.undecided("a part could not be told from zero");
        }
        Ok(best)
    }

    fn flat_constant(&mut self, c: Expr, coefficients: Coefficients) -> Result<Flat, Stop> {
        let ctx = self.ctx;
        let found = constants::zero(ctx, c)?;
        let none = Flat {
            terms: Vec::new(),
            exact: true,
        };
        match found {
            Zero::Yes => return Ok(none),
            Zero::No => {}
            Zero::Where if coefficients == Coefficients::Nonzero => {
                let condition = not_zero(ctx, c)?;
                if !self.conditions.contains(&condition) {
                    self.conditions.push(condition);
                }
            }
            Zero::Unknown if coefficients == Coefficients::Nonzero => {
                return self.undecided("a leading coefficient could not be told from zero");
            }
            Zero::Where | Zero::Unknown => {}
        }
        Ok(Flat {
            terms: vec![Term {
                coefficient: c,
                monomial: Monomial::default(),
            }],
            exact: true,
        })
    }

    /// The rational number that `a/b` is, for constants.
    pub(crate) fn rational_ratio(&mut self, a: Expr, b: Expr) -> Result<Option<Rational>, Stop> {
        let ctx = self.ctx;
        let quotient = ctx.multiply(a, constants::reciprocal(ctx, b)?)?;
        let quotient = constants::unguarded(ctx, quotient)?;
        if let Some(value) = constants::rational_value(ctx, quotient)? {
            return Ok(Some(value));
        }
        for form in ["expand", "cancel"] {
            if let Some(verin_kernel::Value::Expr(value)) = crate::limit::outcome::attempt(
                ctx.call_named(form, &[verin_kernel::Value::Expr(quotient)]),
            )? {
                let value = constants::unguarded(ctx, ctx.force(value)?)?;
                if let Some(value) = constants::rational_value(ctx, value)? {
                    return Ok(Some(value));
                }
            }
        }
        Ok(None)
    }
}
