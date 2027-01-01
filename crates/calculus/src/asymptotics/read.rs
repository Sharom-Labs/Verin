//! Reading a function of `y → +∞` as a germ, adding the scale elements it
//! needs.
//!
//! Every part is shown to be defined on a tail before it is used: a
//! denominator has a nonzero leading coefficient, the argument of a
//! logarithm or of a fractional power a positive one. A germ built from
//! such parts has no zeros near `+∞` unless it is zero (Hardy, *Orders of
//! Infinity*, 1910; M. Rosenlicht, *Hardy fields*, 1983). An exponential
//! with an unbounded argument becomes a power of a scale element times an
//! exponential with a bounded one.

use std::cmp::Ordering;

use verin_kernel::{BuiltinFunction as F, Expr, FactBits, IdMap, IdSet, NodeView, Rational};

use super::constants::{self, whole};
use super::engine::Engine;
use super::flat::{Coefficients, Term};
use super::scale::{Element, Monomial};
use super::tails::Tail;
use crate::limit::outcome::{Stop, constant_sign, is_real};
use crate::series::requirements::{nonzero_argument, not_zero, provably_nonzero};

/// Growing terms of one exponent that are listed one by one.
const LARGEST_EXPONENT_LENGTH: usize = 12;
/// Scale elements that may make up one exponential.
const LARGEST_PRODUCT: usize = 16;

/// Where a germ goes.
pub(crate) enum Tendency {
    /// To the leading term's infinity: `1` or `-1`.
    Infinite(i8),
    /// To a constant, which may be zero.
    Finite(Expr),
}

impl Engine<'_, '_> {
    /// The germ of `e`, a function of the scale's `y`.
    pub(crate) fn read(&mut self, e: Expr, memo: &mut IdMap<Expr, Expr>) -> Result<Expr, Stop> {
        if let Some(&known) = memo.get(&e) {
            return Ok(known);
        }
        self.charge(1)?;
        let ctx = self.ctx;
        let y = self.scale.y;
        let germ = if e == y {
            e
        } else if !ctx.has_free_symbol(e, y)? {
            if !ctx.facts(e)?.is_finite_scalar() {
                return self.undecided("a constant that is not a finite number");
            }
            self.defined_constant(e)?;
            e
        } else {
            let germ = self.read_new(e, memo)?;
            constants::unguarded(ctx, germ)?
        };
        memo.insert(e, germ);
        Ok(germ)
    }

    /// Records where a constant with parameters in it is defined: the
    /// arithmetic of germs may cancel it (`(y/a + 1)·(a/y)`), and nothing
    /// would then say that `a ≠ 0`.
    fn defined_constant(&mut self, e: Expr) -> Result<(), Stop> {
        let ctx = self.ctx;
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !ctx.facts(e)?.bits.contains(FactBits::HAS_PARTIAL)
                || verin_rewriting::free_symbols(ctx, e)?.is_empty()
            {
                continue;
            }
            self.charge(1)?;
            let (function, arguments) = match ctx.view(e)? {
                NodeView::Call {
                    function,
                    arguments,
                } => (function, arguments),
                NodeView::Guarded { value, conditions } => {
                    for &condition in conditions {
                        self.condition(condition);
                    }
                    stack.push(value);
                    continue;
                }
                _ => return self.undecided("a parameter whose domain is not read"),
            };
            let nonzero = if function == F::Log.id() {
                Some(arguments[0])
            } else if function == F::Power.id() {
                constants::rational_value(ctx, arguments[1])?
                    .is_none_or(|exponent| exponent.signum() < 0)
                    .then_some(arguments[0])
            } else {
                let known = [
                    F::Add,
                    F::Multiply,
                    F::Exp,
                    F::Sin,
                    F::Cos,
                    F::Sqrt,
                    F::Magnitude,
                ];
                if !known.iter().any(|builtin| function == builtin.id()) {
                    return self
                        .undecided("a function of a parameter that is not defined everywhere");
                }
                None
            };
            if let Some(u) = nonzero
                && !provably_nonzero(ctx, u)?
            {
                self.condition(not_zero(ctx, u)?);
            }
            stack.extend_from_slice(arguments);
        }
        Ok(())
    }

    pub(crate) fn condition(&mut self, condition: Expr) {
        if !self.conditions.contains(&condition) {
            self.conditions.push(condition);
        }
    }

    fn read_new(&mut self, e: Expr, memo: &mut IdMap<Expr, Expr>) -> Result<Expr, Stop> {
        let ctx = self.ctx;
        let (function, arguments) = match ctx.view(e)? {
            NodeView::Guarded { value, conditions } => {
                for &condition in conditions {
                    self.accept(condition, memo)?;
                }
                return self.read(value, memo);
            }
            NodeView::Call {
                function,
                arguments,
            } => (function, arguments),
            _ => return self.undecided("a kind of value that is not read as a function"),
        };
        if function == F::Power.id() {
            let base = self.read(arguments[0], memo)?;
            if let Some(exponent) = constants::rational_value(ctx, arguments[1])? {
                return self.power_germ(base, &exponent);
            }
            let exponent = self.read(arguments[1], memo)?;
            let log = self.logarithm_germ(base)?;
            return self.exponential_germ(ctx.multiply(exponent, log)?);
        }
        let mut read = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            read.push(self.read(argument, memo)?);
        }
        let is = |builtin: F| function == builtin.id();
        if is(F::Add) {
            return Ok(constants::add(ctx, &read)?);
        }
        if is(F::Multiply) {
            return Ok(constants::multiply(ctx, &read)?);
        }
        if is(F::Exp) {
            return self.exponential_germ(read[0]);
        }
        if is(F::Log) {
            return self.logarithm_germ(read[0]);
        }
        if is(F::Sqrt) {
            return self.power_germ(read[0], &constants::ratio(1, 2)?);
        }
        if is(F::Magnitude) && is_real(ctx, arguments[0])? {
            return Ok(match self.sign(read[0])? {
                -1 => constants::negate(ctx, read[0])?,
                _ => read[0],
            });
        }
        if is(F::Sin) || is(F::Cos) || is(F::Tan) {
            if !is_real(ctx, arguments[0])? {
                return self.undecided("a sine or cosine of an argument that is not real");
            }
            if is(F::Tan) {
                let cosine = self.trigonometric_germ(read[0], Tail::Cosine)?;
                let sine = self.trigonometric_germ(read[0], Tail::Sine)?;
                let inverse = self.power_germ(cosine, &whole(-1))?;
                return Ok(ctx.multiply(sine, inverse)?);
            }
            let tail = if is(F::Sin) { Tail::Sine } else { Tail::Cosine };
            return self.trigonometric_germ(read[0], tail);
        }
        match self.named.of(ctx, function) {
            Some(named) => {
                let original = arguments.to_vec();
                self.special(named, &original, &read)
            }
            None => self.undecided("a function without a known expansion at infinity"),
        }
    }

    /// A guard of the input must hold on a tail; `u ≠ 0` is read.
    fn accept(&mut self, condition: Expr, memo: &mut IdMap<Expr, Expr>) -> Result<(), Stop> {
        let ctx = self.ctx;
        if !ctx.has_free_symbol(condition, self.scale.y)? {
            self.condition(condition);
            return Ok(());
        }
        let Some(u) = nonzero_argument(ctx, condition)? else {
            return self.undecided("a condition of the input that is not of the form u ≠ 0");
        };
        let u = self.read(u, memo)?;
        if self.is_nonzero_germ(u)? {
            Ok(())
        } else {
            self.undecided("the input is defined nowhere near the point")
        }
    }

    /// The sign on a tail: `0` for the zero function.
    pub(crate) fn sign(&mut self, germ: Expr) -> Result<i8, Stop> {
        match self.leading(germ)? {
            None => Ok(0),
            Some(term) => self.sign_of_constant(term.coefficient),
        }
    }

    pub(crate) fn sign_of_constant(&mut self, c: Expr) -> Result<i8, Stop> {
        match constant_sign(self.ctx, c) {
            Err(Stop::Undecided) => self.undecided("the sign of a constant is not known"),
            other => other,
        }
    }

    /// Whether a germ is real on a tail. Its logarithms and fractional powers
    /// were only built of positive germs, and its symbols stand for real
    /// functions, so its constants decide.
    pub(crate) fn is_real_germ(&mut self, germ: Expr) -> Result<bool, Stop> {
        let ctx = self.ctx;
        let mut stack = vec![germ];
        let mut seen = IdSet::default();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            self.charge(1)?;
            if self.fastest(e)?.is_none() {
                if !is_real(ctx, e)? {
                    return Ok(false);
                }
                continue;
            }
            match ctx.view(e)? {
                NodeView::Symbol(_) => {}
                NodeView::Guarded { value, .. } => stack.push(value),
                NodeView::Call { arguments, .. } => stack.extend_from_slice(arguments),
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// The limit of a real germ.
    pub(crate) fn tendency(&mut self, germ: Expr) -> Result<Tendency, Stop> {
        let ctx = self.ctx;
        let Some(term) = self.dominant(germ)? else {
            return Ok(Tendency::Finite(constants::integer(ctx, 0)?));
        };
        Ok(match term.monomial.growth() {
            0 => Tendency::Finite(term.coefficient),
            1 => Tendency::Infinite(self.sign_of_constant(term.coefficient)?),
            _ => Tendency::Finite(constants::integer(ctx, 0)?),
        })
    }

    pub(crate) fn power_germ(&mut self, base: Expr, exponent: &Rational) -> Result<Expr, Stop> {
        let ctx = self.ctx;
        if exponent.is_integer() {
            if exponent.signum() < 0 && !self.is_nonzero_germ(base)? {
                return self.undecided("division by zero near the point");
            }
        } else if self.sign(base)? != 1 {
            return self.undecided("a fractional power of a value that is not positive");
        }
        let power = constants::power(ctx, base, exponent)?;
        Ok(constants::unguarded(ctx, power)?)
    }

    pub(crate) fn logarithm_germ(&mut self, argument: Expr) -> Result<Expr, Stop> {
        let ctx = self.ctx;
        if self.sign(argument)? != 1 {
            return self.undecided("the logarithm of a value that is not positive");
        }
        // log b of a scale element is known without an expansion.
        if let Some(position) = self.scale.position(argument)
            && let Some(log) = self.scale.elements[position].logarithm
        {
            return Ok(log);
        }
        let log = constants::logarithm(ctx, argument)?;
        Ok(constants::unguarded(ctx, log)?)
    }

    /// `exp(u)` as `Π bᵢ^rᵢ·exp(bounded)`.
    pub(crate) fn exponential_germ(&mut self, u: Expr) -> Result<Expr, Stop> {
        let ctx = self.ctx;
        let u = constants::unguarded(ctx, u)?;
        // exp(log c + v) = c·exp(v), whatever c does.
        let (mut factors, rest) = constants::without_logarithms(ctx, u, |_| Ok::<_, Stop>(true))?;
        let mut bounded = constants::unguarded(ctx, constants::add(ctx, &rest)?)?;
        for _ in 0..LARGEST_PRODUCT {
            let term = match self.dominant(bounded)? {
                Some(term) if term.monomial.growth() > 0 => term,
                _ => {
                    factors.push(self.bounded_exponential(bounded)?);
                    return Ok(constants::multiply(ctx, &factors)?);
                }
            };
            if !is_real(ctx, term.coefficient)? {
                return self.undecided("an exponential whose argument has no real leading term");
            }
            let (position, same) = self.locate(&term.monomial);
            if let Some(position) = same {
                let element = self.scale.elements[position].clone();
                let (Some(log), Some((c, _))) = (element.logarithm, element.leading) else {
                    return self.undecided("more iterated logarithms than the scale has");
                };
                let Some(exponent) = self.rational_ratio(term.coefficient, c)? else {
                    return self.undecided(
                        "two exponentials of one class whose exponents have no rational ratio (3^y and 5^y)",
                    );
                };
                factors.push(constants::power(ctx, element.symbol, &exponent)?);
                let mut rest = vec![bounded];
                constants::scaled_terms(ctx, &exponent.negate(), log, &mut rest)?;
                bounded = constants::unguarded(ctx, constants::add(ctx, &rest)?)?;
                continue;
            }
            let Some(position) = position else {
                return self.undecided("an exponent that grows more slowly than the scale reaches");
            };
            let (symbol, sign, log) = self.new_element(bounded, &term, position)?;
            factors.push(constants::power(ctx, symbol, &whole(sign))?);
            let mut rest = vec![bounded];
            constants::scaled_terms(ctx, &whole(-sign), log, &mut rest)?;
            bounded = constants::unguarded(ctx, constants::add(ctx, &rest)?)?;
        }
        self.undecided("an exponential with too many parts")
    }

    /// Where `exp(h)` with `h ~ c·monomial` belongs: at the position of an
    /// element of its class, or after the slower ones.
    fn locate(&self, monomial: &Monomial) -> (Option<usize>, Option<usize>) {
        for (position, element) in self.scale.elements.iter().enumerate().rev() {
            let Some((_, known)) = &element.leading else {
                continue;
            };
            match self.scale.compare(monomial, known) {
                Ordering::Greater => return (Some(position + 1), None),
                Ordering::Equal => return (None, Some(position)),
                Ordering::Less => {}
            }
        }
        (None, None)
    }

    /// Adds `exp(h)` at `position`, where `±h` is the growing part of
    /// `exponent`: its symbol, the sign, and `h`.
    fn new_element(
        &mut self,
        exponent: Expr,
        leading: &Term,
        position: usize,
    ) -> Result<(Expr, i64, Expr), Stop> {
        let ctx = self.ctx;
        if self.scale.is_full() {
            return self.undecided("more exponential scales than one expansion may have");
        }
        let sign = i64::from(self.sign_of_constant(leading.coefficient)?);
        if sign == 0 {
            return self.undecided("a leading coefficient that is zero");
        }
        let flat = self.flat(exponent, LARGEST_EXPONENT_LENGTH, Coefficients::AsTheyAre)?;
        let growing: Vec<&Term> = flat
            .terms
            .iter()
            .take_while(|term| term.monomial.growth() > 0)
            .collect();
        let listed = flat.exact || growing.len() < flat.terms.len();
        let (log, finite) = if listed {
            let mut parts = Vec::with_capacity(growing.len());
            for term in growing {
                if !is_real(ctx, term.coefficient)? {
                    return self.undecided("an exponential whose argument is not real");
                }
                // c·log b with a rational c is the power bᶜ of a slower
                // element, and stays in the exponent for that one.
                let simple = matches!(term.monomial.0.as_slice(), [(symbol, e)]
                    if *e == Rational::ONE
                        && self.scale.elements.iter().any(|b| b.logarithm == Some(*symbol)));
                if simple
                    && term.monomial != leading.monomial
                    && constants::rational_value(ctx, term.coefficient)?.is_some()
                {
                    continue;
                }
                let value = ctx.multiply(term.coefficient, term.monomial.to_expr(ctx)?)?;
                parts.push(constants::scaled(ctx, &whole(sign), value)?);
            }
            (constants::add(ctx, &parts)?, true)
        } else {
            if !is_real(ctx, exponent)? {
                return self.undecided("an exponential whose argument is not real");
            }
            for symbol in verin_rewriting::free_symbols(ctx, exponent)? {
                if self.atoms.contains_key(&symbol) {
                    return self.undecided("an infinite exponent made of special functions");
                }
            }
            let mut parts = Vec::new();
            constants::scaled_terms(ctx, &whole(sign), exponent, &mut parts)?;
            (constants::add(ctx, &parts)?, false)
        };
        let log = constants::unguarded(ctx, log)?;
        if self.fastest(log)?.is_none_or(|fastest| fastest >= position) {
            return self.undecided("an exponent that is not a function of slower scales");
        }
        let symbol = self.scale.fresh_element(ctx)?;
        self.scale.elements.insert(
            position,
            Element {
                symbol,
                logarithm: Some(log),
                leading: Some((
                    constants::scaled(ctx, &whole(sign), leading.coefficient)?,
                    leading.monomial.clone(),
                )),
                finite,
            },
        );
        Ok((symbol, sign, log))
    }

    /// `sin u` or `cos u` for a `u` with a finite limit `a`, by the addition
    /// formula at `a`. With `u → ±∞` there is no expansion in a scale.
    pub(crate) fn trigonometric_germ(&mut self, u: Expr, tail: Tail) -> Result<Expr, Stop> {
        let ctx = self.ctx;
        let Tendency::Finite(a) = self.tendency(u)? else {
            return self.undecided("a sine or cosine that oscillates");
        };
        let small = constants::unguarded(ctx, constants::subtract(ctx, u, a)?)?;
        let sine = self.tail(Tail::Sine, small)?;
        let cosine = self.tail(Tail::Cosine, small)?;
        let sine_at = constants::unguarded(ctx, ctx.construct_builtin(F::Sin, &[a])?)?;
        let cosine_at = constants::unguarded(ctx, ctx.construct_builtin(F::Cos, &[a])?)?;
        let (first, second, sign) = if tail == Tail::Sine {
            (
                ctx.multiply(sine_at, cosine)?,
                ctx.multiply(cosine_at, sine)?,
                1,
            )
        } else {
            (
                ctx.multiply(cosine_at, cosine)?,
                ctx.multiply(sine_at, sine)?,
                -1,
            )
        };
        let second = constants::scaled(ctx, &whole(sign), second)?;
        Ok(ctx.add(first, second)?)
    }
}
