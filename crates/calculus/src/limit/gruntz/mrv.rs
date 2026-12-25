//! The most rapidly varying subexpressions of an exp-log function.
//!
//! Comparability classes: `f` and `g` (both tending to `0` or `±∞`) are in
//! the same class when `log|f|/log|g|` tends to a finite nonzero constant;
//! `f` varies faster when it tends to `±∞`. Only `y` and calls `exp(h)` with
//! `h → ±∞` can be most rapidly varying: `log(u)` varies at most as fast as
//! `u`, and powers with `y` in the exponent are read as `exp(w·log b)`.
//!
//! Other functions vary no faster than their arguments only where that is
//! known ([`super::growth`]): `sinh(y)` and `Γ(y)` do not. A call whose
//! growth is not known leaves the limit undecided. Calls bounded by a power
//! of their argument but not bounded below (`sin(y)` has zeros arbitrarily
//! far out, `erfc(y)` decays faster than `exp(-y)`) mark the set
//! [`Mrv::may_vanish`]: they may not stand in a denominator, and the sign of
//! a coefficient holding one is not read.

use verin_kernel::{BuiltinFunction, Expr, NodeView};

use super::Gruntz;
use super::growth::Growth;
use crate::limit::outcome::{Outcome, Stop};

/// A set of subexpressions of one comparability class.
#[derive(Clone, Debug, Default)]
pub(crate) struct Mrv {
    /// The `exp(h)` calls, in first-met order.
    pub(crate) elements: Vec<Expr>,
    /// Whether `y` itself is in the set.
    pub(crate) has_variable: bool,
    /// Whether some subexpression may be far smaller than its class allows.
    pub(crate) may_vanish: bool,
}

impl Mrv {
    pub(crate) fn is_empty(&self) -> bool {
        self.elements.is_empty() && !self.has_variable
    }

    fn variable() -> Mrv {
        Mrv {
            elements: Vec::new(),
            has_variable: true,
            may_vanish: false,
        }
    }

    fn union(mut self, other: Mrv) -> Mrv {
        for e in other.elements {
            if !self.elements.contains(&e) {
                self.elements.push(e);
            }
        }
        self.has_variable |= other.has_variable;
        self.may_vanish |= other.may_vanish;
        self
    }
}

/// How two classes compare.
#[derive(Clone, Copy)]
pub(super) enum Comparison {
    Faster,
    Same,
    Slower,
}

impl Gruntz<'_, '_> {
    pub(crate) fn mrv(&mut self, e: Expr) -> Result<Mrv, Stop> {
        if !self.mentions(e)? {
            return Ok(Mrv::default());
        }
        if e == self.y {
            return Ok(Mrv::variable());
        }
        let ctx = self.ctx;
        match ctx.view(e)? {
            NodeView::Guarded { value, .. } => self.mrv(value),
            NodeView::Call {
                function,
                arguments,
            } => {
                let is = |builtin: BuiltinFunction| function == builtin.id();
                if is(BuiltinFunction::Exp) {
                    // The mark stays: `exp(u)` is never small itself, but
                    // `exp(u) - 1` is where `u` is.
                    let inner = self.mrv(arguments[0])?;
                    match self.limit(arguments[0])? {
                        Outcome::PositiveInfinity | Outcome::NegativeInfinity => {}
                        Outcome::Value(_) => return Ok(inner),
                        _ => return Err(Stop::Undecided),
                    }
                    let own = Mrv {
                        elements: vec![e],
                        ..Mrv::default()
                    };
                    return self.maximum(own, inner);
                }
                if is(BuiltinFunction::Power) && self.mentions(arguments[1])? {
                    // Rewritten to exp(w·log b) before Gruntz runs; a power
                    // left here was folded back by construction.
                    return Err(Stop::Undecided);
                }
                let mut set = Mrv::default();
                for &argument in arguments {
                    let other = self.mrv(argument)?;
                    set = self.maximum(set, other)?;
                }
                match self.growth(function, arguments, set.may_vanish)? {
                    Growth::Tame => {}
                    Growth::MayVanish => set.may_vanish = true,
                    Growth::Unknown => return Err(Stop::Undecided),
                }
                Ok(set)
            }
            _ => Err(Stop::Undecided),
        }
    }

    /// The faster class of the two, or their union when they are the same.
    fn maximum(&mut self, a: Mrv, b: Mrv) -> Result<Mrv, Stop> {
        if a.is_empty() {
            return Ok(b);
        }
        if b.is_empty() {
            return Ok(a);
        }
        if a.elements.iter().any(|e| b.elements.contains(e)) || (a.has_variable && b.has_variable) {
            return Ok(a.union(b));
        }
        let may_vanish = a.may_vanish || b.may_vanish;
        let representative = |set: &Mrv| set.elements.first().copied();
        let mut faster = match self.compare(representative(&a), representative(&b))? {
            Comparison::Faster => a,
            Comparison::Slower => b,
            Comparison::Same => a.union(b),
        };
        faster.may_vanish = may_vanish;
        Ok(faster)
    }

    /// `lim log|f|/log|g|` for `f`, `g` each `exp(h)` (`Some`) or `y` (`None`).
    fn compare(&mut self, f: Option<Expr>, g: Option<Expr>) -> Result<Comparison, Stop> {
        let ctx = self.ctx;
        match (f, g) {
            (Some(f), None) => {
                if let Some(known) = self.against_variable(f)? {
                    return Ok(known);
                }
            }
            (None, Some(g)) => {
                if let Some(known) = self.against_variable(g)? {
                    return Ok(match known {
                        Comparison::Faster => Comparison::Slower,
                        Comparison::Slower => Comparison::Faster,
                        Comparison::Same => Comparison::Same,
                    });
                }
            }
            _ => {}
        }
        let logarithm = |e: Option<Expr>| -> Result<Expr, Stop> {
            Ok(match e {
                Some(e) => match ctx.view(e)? {
                    NodeView::Call { arguments, .. } => arguments[0],
                    _ => return Err(Stop::Undecided),
                },
                None => ctx.construct_builtin(BuiltinFunction::Log, &[self.y])?,
            })
        };
        let (numerator, denominator) = (logarithm(f)?, logarithm(g)?);
        let minus_one = ctx.integer(verin_kernel::Integer::from_i64(-1))?;
        let ratio = ctx.multiply(numerator, ctx.power(denominator, minus_one)?)?;
        Ok(match self.limit(ratio)? {
            Outcome::PositiveInfinity | Outcome::NegativeInfinity | Outcome::ComplexInfinity(_) => {
                Comparison::Faster
            }
            Outcome::Value(c) => {
                let nonzero = ctx.facts(c)?.bits.contains(verin_kernel::FactBits::NONZERO);
                if nonzero || crate::limit::outcome::constant_sign(ctx, c)? != 0 {
                    Comparison::Same
                } else {
                    Comparison::Slower
                }
            }
            Outcome::NoLimit(_) => return Err(Stop::Undecided),
        })
    }

    /// `exp(h)` against `y`, from the expansion of `h` at `+∞` when it has
    /// one: `h ~ c·y^e·(log y)^k` with `e > 0`, or `e = 0` and `k ≥ 2`, varies
    /// faster than `log y`, and `k = 1` as fast. Comparing through
    /// `lim h/log y` alone would move `y` up into `exp(y)` and ask the same
    /// question again.
    fn against_variable(&mut self, element: Expr) -> Result<Option<Comparison>, Stop> {
        if let Some(&known) = self.against_variable.get(&element) {
            return Ok(known);
        }
        let result = self.leading_comparison_against_variable(element)?;
        self.against_variable.insert(element, result);
        Ok(result)
    }

    fn leading_comparison_against_variable(
        &self,
        element: Expr,
    ) -> Result<Option<Comparison>, Stop> {
        let NodeView::Call { arguments, .. } = self.ctx.view(element)? else {
            return Ok(None);
        };
        let h = arguments[0];
        let place = crate::series::point::Place {
            variable: self.y,
            point: crate::series::point::Point::PositiveInfinity,
            side: crate::series::point::Side::Right,
        };
        let Some(found) = crate::limit::outcome::attempt(crate::series::leading::leading_term(
            self.ctx, h, place,
        ))?
        else {
            return Ok(None);
        };
        // The guards need no `accept` here: `lim h`, taken before for the
        // same `h`, recorded them.
        let crate::series::leading::Leading::Term(term) = found.leading else {
            return Ok(None);
        };
        let top = term.by_log_power.last().map_or(0, |&(k, _)| k);
        Ok(match (term.numerator.signum(), top) {
            // t = 1/y: a negative exponent of t is a positive power of y.
            (-1, _) => Some(Comparison::Faster),
            // log(y)²/(log(y) + 1): the powers of log y don't add up.
            (0, _) if term.varies => None,
            (0, 1) => Some(Comparison::Same),
            (0, k) if k >= 2 => Some(Comparison::Faster),
            _ => None,
        })
    }
}
