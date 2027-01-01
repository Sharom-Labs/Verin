//! The state of one computation, and the expansion of a germ in one scale
//! element.
//!
//! A *germ* is an expression in the scale's symbols and in *atoms*, symbols
//! that stand for the tail of a special function ([`super::tails`]). It is
//! built by sums, products, rational powers of eventually positive germs
//! (integer powers of eventually nonzero ones), `exp` of bounded germs, and
//! `log` of eventually positive ones; [`super::read`] makes no others.
//! Expanding one in the fastest element it mentions, with exact
//! coefficients, and then each coefficient in slower elements, is the
//! multiseries algorithm of Richardson, Salvy, Shackell, and van der Hoeven
//! (ISSAC 1996, section 3); for the leading term alone it is Gruntz's.

use std::rc::Rc;

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, IdMap, NodeView, Rational};

use super::constants::{self, whole};
use super::level::Level;
use super::scale::Scale;
use super::tails::{self, Tail};
use crate::derivative::named::NamedFunctions;
use crate::limit::outcome::Stop;

/// Work units (expansions of a node, and terms of a composition).
const BUDGET: u32 = 20_000;
/// How often an expansion is repeated with more terms when terms cancel.
const RETRIES: u32 = 7;
/// Expansions nest at most this deep.
const DEPTH: u32 = 200;

/// A function of a germ that has a series where the germ is small.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Atom {
    Tail {
        tail: Tail,
        /// The small argument `w`.
        small: Expr,
    },
    /// `W(u) - ℓ₁ + ℓ₂`, with `s = 1/ℓ₁` and `t = ℓ₂/ℓ₁`.
    Lambert { s: Expr, t: Expr },
}

/// Expansions of one germ in one element, by the floor they were asked for.
type Known = Vec<(Rational, Rc<Level>)>;

pub(crate) struct Engine<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    pub(crate) scale: Scale,
    pub(crate) atoms: IdMap<Expr, Atom>,
    /// The fastest element in a germ.
    fastest: IdMap<Expr, Option<Expr>>,
    known: IdMap<(Expr, Expr), Known>,
    /// What the steps need of the parameters.
    pub(crate) conditions: Vec<Expr>,
    /// Why the computation stopped, for the reader.
    pub(crate) reason: Option<&'static str>,
    pub(crate) named: NamedFunctions,
    /// The special functions whose series were used.
    pub(crate) used: Vec<super::special::Use>,
    /// Arguments of gamma functions met, with the germ of each logarithm.
    pub(crate) gammas: Vec<(Expr, Expr)>,
    spent: u32,
    depth: u32,
}

impl<'c, 'w> Engine<'c, 'w> {
    pub(crate) fn new(ctx: &'c Ctx<'w>, y: Expr) -> Result<Self, Error> {
        Ok(Engine {
            ctx,
            scale: Scale::new(ctx, y)?,
            atoms: IdMap::default(),
            fastest: IdMap::default(),
            known: IdMap::default(),
            conditions: Vec::new(),
            reason: None,
            named: NamedFunctions::default(),
            used: Vec::new(),
            gammas: Vec::new(),
            spent: 0,
            depth: 0,
        })
    }

    /// Stops, keeping the first reason.
    pub(crate) fn undecided<T>(&mut self, reason: &'static str) -> Result<T, Stop> {
        self.reason.get_or_insert(reason);
        Err(Stop::Undecided)
    }

    pub(crate) fn charge(&mut self, units: u32) -> Result<(), Stop> {
        self.ctx.check().map_err(Error::from)?;
        self.spent = self.spent.saturating_add(units);
        if self.spent > BUDGET {
            return self.undecided("the work limit of one expansion is reached");
        }
        Ok(())
    }

    /// The position of the fastest scale element in `e`, also inside atoms.
    pub(crate) fn fastest(&mut self, e: Expr) -> Result<Option<usize>, Stop> {
        Ok(self
            .fastest_symbol(e)?
            .and_then(|symbol| self.scale.position(symbol)))
    }

    fn fastest_symbol(&mut self, e: Expr) -> Result<Option<Expr>, Stop> {
        if let Some(&known) = self.fastest.get(&e) {
            return Ok(known);
        }
        self.charge(1)?;
        let ctx = self.ctx;
        let inside: Vec<Expr> = match ctx.view(e)? {
            NodeView::Symbol(_) => {
                if self.scale.position(e).is_some() {
                    self.fastest.insert(e, Some(e));
                    return Ok(Some(e));
                }
                match self.atoms.get(&e) {
                    Some(&Atom::Tail { small, .. }) => vec![small],
                    Some(&Atom::Lambert { s, t }) => vec![s, t],
                    None => Vec::new(),
                }
            }
            NodeView::Call { arguments, .. } => arguments.to_vec(),
            NodeView::Guarded { value, .. } => vec![value],
            _ => Vec::new(),
        };
        let mut best: Option<(usize, Expr)> = None;
        for part in inside {
            if let Some(symbol) = self.fastest_symbol(part)?
                && let Some(position) = self.scale.position(symbol)
                && best.is_none_or(|(known, _)| position > known)
            {
                best = Some((position, symbol));
            }
        }
        // The order of elements never changes, so this stays true when more
        // are added.
        let result = best.map(|(_, symbol)| symbol);
        self.fastest.insert(e, result);
        Ok(result)
    }

    /// The expansion of `e` in the element at `position`, with every
    /// exponent above `floor` if the cancellation allows it: the cut says
    /// what was reached.
    pub(crate) fn expand(
        &mut self,
        e: Expr,
        position: usize,
        floor: &Rational,
    ) -> Result<Rc<Level>, Stop> {
        let element = self.scale.elements[position].symbol;
        if self.fastest(e)?.is_none_or(|fastest| fastest < position) {
            return Ok(Rc::new(Level::constant(e)));
        }
        if let Some(known) = self.known.get(&(e, element))
            && let Some((_, level)) = known.iter().find(|(asked, level)| {
                asked <= floor || level.cut.is_none() || level.reaches(floor)
            })
        {
            return Ok(level.clone());
        }
        if self.depth >= DEPTH {
            return self.undecided("the expression is nested too deeply");
        }
        self.depth += 1;
        let level = self.expand_new(e, position, element, floor);
        self.depth -= 1;
        let level = Rc::new(level?);
        self.known
            .entry((e, element))
            .or_default()
            .push((floor.clone(), level.clone()));
        Ok(level)
    }

    /// The same, asking for more terms until `floor` is reached.
    pub(crate) fn expand_to(
        &mut self,
        e: Expr,
        position: usize,
        floor: &Rational,
    ) -> Result<Rc<Level>, Stop> {
        let mut asked = floor.clone();
        let mut step = whole(1);
        for _ in 0..RETRIES {
            let level = self.expand(e, position, &asked)?;
            match &level.cut {
                Some(cut) if cut > floor => {
                    let run = self.ctx.run();
                    let missing = cut.subtract(floor, run).map_err(Error::from)?;
                    asked = asked
                        .subtract(&missing.max(step.clone()), run)
                        .map_err(Error::from)?;
                    step = step.add(&step, run).map_err(Error::from)?;
                }
                _ => return Ok(level),
            }
        }
        self.undecided("the leading terms cancel further than the expansion was carried")
    }

    fn expand_new(
        &mut self,
        e: Expr,
        position: usize,
        element: Expr,
        floor: &Rational,
    ) -> Result<Level, Stop> {
        self.charge(1)?;
        let ctx = self.ctx;
        if e == element {
            let one = constants::integer(ctx, 1)?;
            return Ok(Level::term(Rational::ONE, one));
        }
        match ctx.view(e)? {
            NodeView::Symbol(_) => match self.atoms.get(&e).copied() {
                Some(atom) => self.expand_atom(atom, position, floor),
                None => self.undecided("an unknown symbol in a germ"),
            },
            NodeView::Guarded { value, .. } => {
                Ok(self.expand(value, position, floor)?.as_ref().clone())
            }
            NodeView::Call {
                function,
                arguments,
            } => {
                if function == F::Add.id() {
                    let mut parts = Vec::with_capacity(arguments.len());
                    for &term in arguments {
                        parts.push(self.expand(term, position, floor)?.as_ref().clone());
                    }
                    return Ok(Level::sum(ctx, &parts)?);
                }
                if function == F::Multiply.id() {
                    return self.expand_product(arguments, position, floor);
                }
                if function == F::Sqrt.id() {
                    let half = constants::ratio(1, 2)?;
                    return self.expand_power(arguments[0], &half, position, floor);
                }
                if function == F::Power.id()
                    && let Some(exponent) = constants::rational_value(ctx, arguments[1])?
                {
                    return self.expand_power(arguments[0], &exponent, position, floor);
                }
                if function == F::Exp.id() {
                    return self.expand_exponential(arguments[0], position, floor);
                }
                if function == F::Log.id() {
                    return self.expand_logarithm(arguments[0], position, element, floor);
                }
                self.undecided("a function without an expansion here")
            }
            _ => self.undecided("a kind of value without an expansion"),
        }
    }

    fn expand_product(
        &mut self,
        factors: &[Expr],
        position: usize,
        floor: &Rational,
    ) -> Result<Level, Stop> {
        let ctx = self.ctx;
        let run = ctx.run();
        let mut tops = Vec::with_capacity(factors.len());
        let mut total = Rational::ZERO;
        for &factor in factors {
            let Some(top) = self.expand(factor, position, floor)?.top() else {
                return Ok(Level::default());
            };
            total = total.add(&top, run).map_err(Error::from)?;
            tops.push(top);
        }
        let mut product = Level::constant(constants::integer(ctx, 1)?);
        // What the factors not yet multiplied can still add.
        let mut rest = total.clone();
        for (&factor, top) in factors.iter().zip(&tops) {
            // A term of this factor matters above floor - (total - top).
            let own = floor
                .subtract(&total, run)
                .and_then(|value| value.add(top, run))
                .map_err(Error::from)?;
            let level = self.expand(factor, position, &own)?;
            rest = rest.subtract(top, run).map_err(Error::from)?;
            let partial = floor.subtract(&rest, run).map_err(Error::from)?;
            self.charge((product.terms.len() * level.terms.len()) as u32)?;
            product = Level::product(ctx, &product, &level, &partial)?;
        }
        Ok(product)
    }

    /// `e = c·b^exponent·(1 + v)`: the leading term, whose coefficient is
    /// proved nonzero, and `v` above `relative`.
    fn leading_factor(
        &mut self,
        e: Expr,
        position: usize,
        relative: &Rational,
    ) -> Result<(Expr, Rational, Level), Stop> {
        let ctx = self.ctx;
        let run = ctx.run();
        let mut floor = relative.clone();
        let mut step = whole(2);
        for _ in 0..RETRIES {
            let level = self.expand(e, position, &floor)?;
            for (exponent, coefficient) in &level.terms {
                if !self.is_nonzero_germ(*coefficient)? {
                    continue;
                }
                let needed = exponent.add(relative, run).map_err(Error::from)?;
                let level = if level.reaches(&needed) {
                    level.clone()
                } else {
                    self.expand_to(e, position, &needed)?
                };
                let inverse = constants::reciprocal(ctx, *coefficient)?;
                let mut small = Level {
                    terms: level
                        .terms
                        .iter()
                        .filter(|(other, _)| other < exponent)
                        .cloned()
                        .collect(),
                    cut: level.cut.clone(),
                };
                small =
                    small.shifted(ctx, &exponent.negate(), constants::unguarded(ctx, inverse)?)?;
                return Ok((*coefficient, exponent.clone(), small));
            }
            if level.cut.is_none() {
                return self.undecided("a denominator, or the argument of a logarithm, is zero");
            }
            floor = floor.subtract(&step, run).map_err(Error::from)?;
            step = step.add(&step, run).map_err(Error::from)?;
        }
        self.undecided("the leading coefficient of a part could not be told from zero")
    }

    fn expand_power(
        &mut self,
        base: Expr,
        exponent: &Rational,
        position: usize,
        floor: &Rational,
    ) -> Result<Level, Stop> {
        let ctx = self.ctx;
        let run = ctx.run();
        // A short natural power needs no leading coefficient.
        if exponent.is_integer()
            && let Some(n @ 1..=12) = exponent.numerator().to_i64()
        {
            let factors = vec![base; n as usize];
            return self.expand_product(&factors, position, floor);
        }
        // The leading exponent first, then as many terms as it asks for.
        let (_, lead, _) = self.leading_factor(base, position, &whole(0))?;
        let scaled = lead.multiply(exponent, run).map_err(Error::from)?;
        let relative = floor.subtract(&scaled, run).map_err(Error::from)?;
        let relative = relative.min(whole(0));
        let (c, _, v) = self.leading_factor(base, position, &relative)?;
        let mut binomial = Rational::ONE;
        let series = self.compose(&v, &relative, |_, n| {
            if n > 0 {
                // C(r, n) = C(r, n-1)·(r - n + 1)/n
                let factor = exponent.subtract(&whole(n as i64 - 1), run)?;
                binomial = binomial
                    .multiply(&factor, run)?
                    .divide(&whole(n as i64), run)?;
            }
            if binomial.is_zero() {
                return Ok(None);
            }
            ctx.rational(binomial.clone()).map(Some)
        })?;
        let leading = constants::power(ctx, c, exponent)?;
        Ok(series.shifted(ctx, &scaled, constants::unguarded(ctx, leading)?)?)
    }

    fn expand_exponential(
        &mut self,
        argument: Expr,
        position: usize,
        floor: &Rational,
    ) -> Result<Level, Stop> {
        let ctx = self.ctx;
        let floor = floor.clone().min(whole(0));
        let level = self.expand_to(argument, position, &floor)?;
        let mut small = Level {
            terms: Vec::new(),
            cut: level.cut.clone(),
        };
        // `O(b⁰)` could hide a constant term, and a factor that it makes.
        if level.cut.as_ref().is_some_and(|cut| cut.signum() >= 0) {
            return self.expand_exponential(argument, position, &whole(-1));
        }
        for (exponent, coefficient) in &level.terms {
            match exponent.signum() {
                1 => {
                    if self.is_nonzero_germ(*coefficient)? {
                        return self.undecided("the argument of an exponential is not bounded");
                    }
                }
                0 => {}
                _ => small.terms.push((exponent.clone(), *coefficient)),
            }
        }
        let run = ctx.run();
        let mut factorial = Rational::ONE;
        let series = self.compose(&small, &floor, |_, n| {
            if n > 0 {
                factorial = factorial.divide(&whole(n as i64), run)?;
            }
            ctx.rational(factorial.clone()).map(Some)
        })?;
        match level.middle() {
            Some(middle) => {
                let factor = constants::unguarded(ctx, constants::exponential(ctx, middle)?)?;
                Ok(series.shifted(ctx, &whole(0), factor)?)
            }
            None => Ok(series),
        }
    }

    fn expand_logarithm(
        &mut self,
        argument: Expr,
        position: usize,
        element: Expr,
        floor: &Rational,
    ) -> Result<Level, Stop> {
        let ctx = self.ctx;
        let floor = floor.clone().min(whole(0));
        let (c, exponent, v) = self.leading_factor(argument, position, &floor)?;
        let series = self.compose(&v, &floor, |_, n| {
            let value = match n {
                0 => Rational::ZERO,
                _ if n % 2 == 1 => constants::ratio(1, n as i64)?,
                _ => constants::ratio(-1, n as i64)?,
            };
            ctx.rational(value).map(Some)
        })?;
        let mut middle = vec![constants::unguarded(ctx, constants::logarithm(ctx, c)?)?];
        if !exponent.is_zero() {
            let at = self.scale.position(element);
            let Some(log) = at.and_then(|at| self.scale.elements[at].logarithm) else {
                return self.undecided("more iterated logarithms than the scale has");
            };
            constants::scaled_terms(ctx, &exponent, log, &mut middle)?;
        }
        let middle = Level::constant(constants::add(ctx, &middle)?);
        Ok(Level::sum(ctx, &[middle, series])?)
    }

    /// `Σ tₙ·vⁿ` for a `v` with negative exponents only.
    fn compose(
        &mut self,
        v: &Level,
        floor: &Rational,
        mut coefficient: impl FnMut(&Ctx<'w>, usize) -> Result<Option<Expr>, Error>,
    ) -> Result<Level, Stop> {
        let ctx = self.ctx;
        let run = ctx.run();
        let mut parts = Vec::new();
        if let Some(first) = coefficient(ctx, 0)? {
            parts.push(Level::constant(first));
        } else {
            return Ok(Level::default());
        }
        let Some(top) = v.top() else {
            return Ok(Level::sum(ctx, &parts)?);
        };
        if top.signum() >= 0 {
            return self.undecided("an argument that should be small is not");
        }
        let mut power = Level::constant(constants::integer(ctx, 1)?);
        let mut reached = Rational::ZERO;
        for n in 1..=tails::LARGEST_INDEX {
            reached = reached.add(&top, run).map_err(Error::from)?;
            let Some(t) = coefficient(ctx, n)? else {
                // The series ends: nothing is left out.
                return Ok(Level::sum(ctx, &parts)?);
            };
            if reached <= *floor || n == tails::LARGEST_INDEX {
                // All later terms have exponents at most this.
                parts.push(Level {
                    terms: Vec::new(),
                    cut: Some(reached.clone()),
                });
                break;
            }
            self.charge((power.terms.len() * v.terms.len()) as u32 + 1)?;
            power = Level::product(ctx, &power, v, floor)?;
            if power.is_exactly_zero() {
                break;
            }
            parts.push(power.shifted(ctx, &whole(0), t)?);
        }
        Ok(Level::sum(ctx, &parts)?)
    }

    fn expand_atom(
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
            for m in 1..=degree {
                let k = degree - m;
                let c = ctx.rational(tails::lambert(ctx, k, m)?)?;
                let product = Level::product(ctx, &powers_s[k], &powers_t[m], floor)?;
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
        let symbol = self.scale.fresh(self.ctx, "Reals")?;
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
        let symbol = self.scale.fresh(self.ctx, "Reals")?;
        self.atoms.insert(symbol, Atom::Lambert { s, t });
        Ok(symbol)
    }
}
