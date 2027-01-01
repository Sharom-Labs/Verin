//! The expansions of atoms: symbols of a germ that stand for the tail of a
//! special function, or for the series part of Lambert's function.

use verin_kernel::{Error, Expr, Rational};

use super::constants::{self, whole};
use super::engine::{Atom, Engine};
use super::level::Level;
use super::tails::{self, Tail};
use crate::limit::outcome::Stop;

impl Engine<'_, '_> {
    pub(super) fn expand_atom(
        &mut self,
        atom: Atom,
        position: usize,
        floor: &Rational,
    ) -> Result<Level, Stop> {
        let ctx = self.ctx;
        let floor = floor.clone().min(whole(0));
        match atom {
            Atom::Tail { tail, small } => {
                let level = self.expand_to(small, position, &floor.clone().min(whole(-1)))?;
                if let Some(middle) = level.middle()
                    && !constants::formally_zero(ctx, middle)?
                {
                    return self.expand_shifted_tail(tail, middle, &level, &floor);
                }
                if level.terms.iter().any(|(e, _)| e.signum() > 0) {
                    return self.undecided("the argument of a tail is not small");
                }
                let small = Level {
                    terms: level
                        .terms
                        .iter()
                        .filter(|(e, _)| e.signum() < 0)
                        .cloned()
                        .collect(),
                    cut: level.cut.clone(),
                };
                self.compose(&small, &floor, |ctx, n| tail.coefficient(ctx, n))
            }
            Atom::Lambert { s, t } => self.expand_lambert(s, t, position, &floor),
        }
    }

    /// `F(w₀ + v)` with `w₀` small in a slower element: only where an
    /// addition formula gives the derivatives of `F` at `w₀`.
    fn expand_shifted_tail(
        &mut self,
        tail: Tail,
        middle: Expr,
        level: &Level,
        floor: &Rational,
    ) -> Result<Level, Stop> {
        let ctx = self.ctx;
        if !matches!(tail, Tail::Sine | Tail::Cosine)
            || level.terms.iter().any(|(e, _)| e.signum() > 0)
        {
            return self.undecided(
                "the argument of a special function has parts of different speed (log Γ(y + exp(-y)))",
            );
        }
        let small = Level {
            terms: level
                .terms
                .iter()
                .filter(|(e, _)| e.signum() < 0)
                .cloned()
                .collect(),
            cut: level.cut.clone(),
        };
        let sine = self.compose(&small, floor, |ctx, n| Tail::Sine.coefficient(ctx, n))?;
        let cosine = self.compose(&small, floor, |ctx, n| Tail::Cosine.coefficient(ctx, n))?;
        let sine_middle = self.tail(Tail::Sine, middle)?;
        let cosine_middle = self.tail(Tail::Cosine, middle)?;
        let parts = if tail == Tail::Sine {
            [(cosine, sine_middle, 1), (sine, cosine_middle, 1)]
        } else {
            [(cosine, cosine_middle, 1), (sine, sine_middle, -1)]
        };
        let mut shifted = Vec::with_capacity(2);
        for (series, factor, sign) in parts {
            let factor = constants::scaled(ctx, &whole(sign), factor)?;
            shifted.push(series.shifted(ctx, &whole(0), factor)?);
        }
        Ok(Level::sum(ctx, &shifted)?)
    }

    fn expand_lambert(
        &mut self,
        s: Expr,
        t: Expr,
        position: usize,
        floor: &Rational,
    ) -> Result<Level, Stop> {
        let ctx = self.ctx;
        let run = ctx.run();
        let asked = floor.clone().min(whole(-1));
        let s = self.expand_to(s, position, &asked)?;
        let t = self.expand_to(t, position, &asked)?;
        let (Some(top_s), Some(top_t)) = (s.top(), t.top()) else {
            return self.undecided("a logarithm in Lambert's function is zero");
        };
        let top = top_s.max(top_t);
        if top.signum() >= 0 {
            return self
                .undecided("the argument of Lambert's function has parts of different speed");
        }
        let one = Level::constant(constants::integer(ctx, 1)?);
        // Powers of s and t, by exponent.
        let mut powers_s = vec![one.clone()];
        let mut powers_t = vec![one];
        let mut parts = Vec::new();
        let mut reached = Rational::ZERO;
        for degree in 1..=tails::LARGEST_INDEX {
            reached = reached.add(&top, run).map_err(Error::from)?;
            if reached <= *floor || degree == tails::LARGEST_INDEX {
                parts.push(Level {
                    terms: Vec::new(),
                    cut: Some(reached),
                });
                break;
            }
            self.charge((degree * (s.terms.len() + t.terms.len())) as u32)?;
            powers_s.push(Level::product(ctx, &powers_s[degree - 1], &s, floor)?);
            powers_t.push(Level::product(ctx, &powers_t[degree - 1], &t, floor)?);
            // Both have the powers 0 to degree.
            for (k, (power_s, power_t)) in powers_s.iter().zip(powers_t.iter().rev()).enumerate() {
                if k == degree {
                    continue;
                }
                let c = ctx.rational(tails::lambert(ctx, k, degree - k)?)?;
                let product = Level::product(ctx, power_s, power_t, floor)?;
                parts.push(product.shifted(ctx, &whole(0), c)?);
            }
        }
        Ok(Level::sum(ctx, &parts)?)
    }

    /// The atom `tail(small)`, the same symbol for the same function.
    pub(crate) fn tail(&mut self, tail: Tail, small: Expr) -> Result<Expr, Stop> {
        if self.fastest(small)?.is_none() {
            // A constant small value can only be zero.
            if !constants::formally_zero(self.ctx, small)? {
                return self.undecided("a part could not be told from zero");
            }
            return match tail.coefficient(self.ctx, 0)? {
                Some(value) => Ok(value),
                None => Ok(constants::integer(self.ctx, 0)?),
            };
        }
        let same = self.atoms.iter().find_map(|(&symbol, atom)| match atom {
            Atom::Tail {
                tail: other,
                small: argument,
            } if *other == tail && *argument == small => Some(symbol),
            _ => None,
        });
        if let Some(symbol) = same {
            return Ok(symbol);
        }
        let symbol = self.scale.fresh_atom(self.ctx)?;
        self.atoms.insert(symbol, Atom::Tail { tail, small });
        Ok(symbol)
    }

    pub(crate) fn lambert_atom(&mut self, s: Expr, t: Expr) -> Result<Expr, Stop> {
        let same = self.atoms.iter().find_map(|(&symbol, atom)| match atom {
            Atom::Lambert { s: a, t: b } if *a == s && *b == t => Some(symbol),
            _ => None,
        });
        if let Some(symbol) = same {
            return Ok(symbol);
        }
        let symbol = self.scale.fresh_atom(self.ctx)?;
        self.atoms.insert(symbol, Atom::Lambert { s, t });
        Ok(symbol)
    }
}
