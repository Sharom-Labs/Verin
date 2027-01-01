//! Truncated series in one scale element, with exact coefficients.
//!
//! At the element `b`, a function is `Σ aⱼ·b^eⱼ + O(b^cut)`, the `aⱼ` exact
//! functions of the slower elements (germs), the exponents descending. The
//! remainder `O(b^cut)` is meant up to factors slower than any power of
//! `b`: what it leaves out has exponents `≤ cut` only. A series without a
//! cut is exact.
//!
//! Keeping coefficients exact is what lets terms beyond all orders be seen:
//! in `exp(1/y - exp(-y)) - exp(1/y)` the coefficient of `exp(y)⁰` is the
//! function `exp(1/y) - exp(1/y)`, which is zero, not merely small.

use verin_kernel::{Ctx, Error, Expr, Rational};

use super::constants;

/// Terms of one series; more are an error of the caller's request.
const LARGEST_LENGTH: usize = 600;

#[derive(Clone, Debug, Default)]
pub(crate) struct Level {
    /// Exponents descending, each once.
    pub(crate) terms: Vec<(Rational, Expr)>,
    pub(crate) cut: Option<Rational>,
}

fn larger(a: Option<Rational>, b: Option<Rational>) -> Option<Rational> {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.max(b)),
        (a, None) => a,
        (None, b) => b,
    }
}

impl Level {
    /// A function of slower elements only.
    pub(crate) fn constant(e: Expr) -> Level {
        Level::term(Rational::ZERO, e)
    }

    pub(crate) fn term(exponent: Rational, coefficient: Expr) -> Level {
        Level {
            terms: vec![(exponent, coefficient)],
            cut: None,
        }
    }

    pub(crate) fn is_exactly_zero(&self) -> bool {
        self.terms.is_empty() && self.cut.is_none()
    }

    /// An upper bound of all exponents; `None` for the exact zero.
    pub(crate) fn top(&self) -> Option<Rational> {
        self.terms
            .first()
            .map(|(e, _)| e.clone())
            .or_else(|| self.cut.clone())
    }

    /// Whether every exponent above `floor` is known.
    pub(crate) fn reaches(&self, floor: &Rational) -> bool {
        self.cut.as_ref().is_none_or(|cut| cut <= floor)
    }

    /// The coefficient of `b⁰`, if there is a term.
    pub(crate) fn middle(&self) -> Option<Expr> {
        self.terms
            .iter()
            .find(|(e, _)| e.is_zero())
            .map(|(_, c)| *c)
    }

    /// Joins like exponents, drops what the cut covers and literal zeros.
    fn normalized(
        ctx: &Ctx<'_>,
        mut terms: Vec<(Rational, Expr)>,
        cut: Option<Rational>,
    ) -> Result<Level, Error> {
        if let Some(cut) = &cut {
            terms.retain(|(e, _)| e > cut);
        }
        terms.sort_by(|a, b| b.0.cmp(&a.0));
        let mut joined: Vec<(Rational, Expr)> = Vec::new();
        let mut index = 0;
        while index < terms.len() {
            ctx.check()?;
            let exponent = terms[index].0.clone();
            let mut same = Vec::new();
            while index < terms.len() && terms[index].0 == exponent {
                same.push(terms[index].1);
                index += 1;
            }
            let sum = constants::unguarded(ctx, constants::add(ctx, &same)?)?;
            if constants::rational_value(ctx, sum)?.is_none_or(|value| !value.is_zero()) {
                joined.push((exponent, sum));
            }
        }
        let mut cut = cut;
        if joined.len() > LARGEST_LENGTH {
            cut = Some(joined[LARGEST_LENGTH].0.clone());
            joined.truncate(LARGEST_LENGTH);
        }
        Ok(Level { terms: joined, cut })
    }

    pub(crate) fn sum(ctx: &Ctx<'_>, parts: &[Level]) -> Result<Level, Error> {
        let mut terms = Vec::new();
        let mut cut = None;
        for part in parts {
            terms.extend(part.terms.iter().cloned());
            cut = larger(cut, part.cut.clone());
        }
        Level::normalized(ctx, terms, cut)
    }

    /// `coefficient·b^exponent` times this.
    pub(crate) fn shifted(
        &self,
        ctx: &Ctx<'_>,
        exponent: &Rational,
        coefficient: Expr,
    ) -> Result<Level, Error> {
        let mut terms = Vec::with_capacity(self.terms.len());
        for (e, c) in &self.terms {
            ctx.check()?;
            let product = ctx.multiply(coefficient, *c)?;
            terms.push((
                e.add(exponent, ctx.run())?,
                constants::unguarded(ctx, product)?,
            ));
        }
        let cut = match &self.cut {
            Some(cut) => Some(cut.add(exponent, ctx.run())?),
            None => None,
        };
        Ok(Level { terms, cut })
    }

    /// The product, without the terms at or below `floor`.
    pub(crate) fn product(
        ctx: &Ctx<'_>,
        a: &Level,
        b: &Level,
        floor: &Rational,
    ) -> Result<Level, Error> {
        let (Some(top_a), Some(top_b)) = (a.top(), b.top()) else {
            return Ok(Level::default());
        };
        let run = ctx.run();
        let mut cut = None;
        if let Some(cut_a) = &a.cut {
            cut = larger(cut, Some(cut_a.add(&top_b, run)?));
        }
        if let Some(cut_b) = &b.cut {
            cut = larger(cut, Some(cut_b.add(&top_a, run)?));
        }
        let mut terms = Vec::new();
        for (ea, ca) in &a.terms {
            for (eb, cb) in &b.terms {
                ctx.check()?;
                let exponent = ea.add(eb, run)?;
                if exponent <= *floor {
                    // The exponents of `b` only descend from here.
                    cut = larger(cut, Some(exponent));
                    break;
                }
                let product = ctx.multiply(*ca, *cb)?;
                terms.push((exponent, constants::unguarded(ctx, product)?));
            }
        }
        Level::normalized(ctx, terms, cut)
    }
}
