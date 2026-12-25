//! Asymptotic equivalents: `f ~ g` as `y → +∞` means `f/g → 1`, so `f` and
//! `g` have the same limit, and so have `f·h` and `g·h`. Gruntz's algorithm
//! compares exp-log functions only; a function such as `Γ` or `I₀` whose
//! growth is known is replaced by an exp-log equivalent here, where an
//! equivalent may stand in for it:
//!
//! - products and constant powers of equivalents are equivalents;
//! - a sum is equivalent to its dominant term times the sum of the ratios'
//!   limits, when that is not zero (`Γ(y) - Γ(y)` cancels, and is not read);
//! - `log f ~ log g` when `g` tends to `∞` or to `0` from above;
//! - `exp f ~ exp g` needs `f - g → 0`, so only an exp-log `f` is read.

use verin_kernel::{BuiltinFunction as F, Expr, Integer, NodeView, Rational};
use verin_rewriting::substitute_exact;

use super::Gruntz;
use crate::derivative::named::{Named, NamedFunctions};
use crate::limit::exp_log;
use crate::limit::outcome::{Outcome, Stop, attempt, is_real, soften};

/// Calls nested deeper than this are not read.
const DEPTH: u32 = 24;

impl Gruntz<'_, '_> {
    /// An exp-log function `g ~ e`, where one is known.
    pub(crate) fn equivalent(&mut self, e: Expr) -> Result<Option<Expr>, Stop> {
        self.equivalent_at(e, 0)
    }

    fn equivalent_at(&mut self, e: Expr, depth: u32) -> Result<Option<Expr>, Stop> {
        let ctx = self.ctx;
        ctx.check().map_err(verin_kernel::Error::from)?;
        if depth > DEPTH {
            return Ok(None);
        }
        if exp_log(ctx, e)? {
            return Ok(Some(e));
        }
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            return Ok(None);
        };
        let is = |builtin: F| function == builtin.id();
        let known = if is(F::Multiply) {
            let mut factors = Vec::with_capacity(arguments.len());
            for &factor in arguments {
                match self.equivalent_at(factor, depth + 1)? {
                    Some(g) => factors.push(g),
                    None => return Ok(None),
                }
            }
            attempt(ctx.construct_builtin(F::Multiply, &factors))?
        } else if is(F::Add) {
            self.dominant_term(arguments, depth)?
        } else if is(F::Power) || is(F::Sqrt) {
            let Some(g) = self.equivalent_at(arguments[0], depth + 1)? else {
                return Ok(None);
            };
            let integer = is(F::Power) && matches!(ctx.view(arguments[1])?, NodeView::Integer(_));
            // On the cut the sides of f and g may differ.
            if !integer && (!is_real(ctx, arguments[0])? || soften(self.sign(g))? != Some(1)) {
                return Ok(None);
            }
            let mut rebuilt = arguments.to_vec();
            rebuilt[0] = g;
            attempt(ctx.construct(function, &rebuilt))?
        } else if is(F::Log) {
            let Some(g) = self.equivalent_at(arguments[0], depth + 1)? else {
                return Ok(None);
            };
            let large = match soften(self.limit(g))? {
                Some(Outcome::PositiveInfinity) => true,
                Some(Outcome::Value(c)) => {
                    matches!(ctx.view(c)?, NodeView::Integer(n) if n.is_zero())
                        && is_real(ctx, arguments[0])?
                        && soften(self.sign(g))? == Some(1)
                }
                _ => false,
            };
            if !large {
                return Ok(None);
            }
            attempt(ctx.construct_builtin(F::Log, &[g]))?
        } else if let Some(named) = NamedFunctions::default().of(ctx, function) {
            let arguments = arguments.to_vec();
            self.special(named, &arguments)?
        } else {
            None
        };
        if known.is_some() {
            return Ok(known);
        }
        // A nonzero finite limit is an equivalent.
        Ok(match soften(self.limit(e))? {
            Some(Outcome::Value(c)) if self.nonzero(c)? => Some(c),
            _ => None,
        })
    }

    /// The dominant term of a sum times the sum of the ratios' limits.
    fn dominant_term(&mut self, terms: &[Expr], depth: u32) -> Result<Option<Expr>, Stop> {
        let ctx = self.ctx;
        let one = ctx.integer(Integer::ONE)?;
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        let mut dominant: Option<Expr> = None;
        let mut total = one;
        for &term in terms {
            let Some(g) = self.equivalent_at(term, depth + 1)? else {
                return Ok(None);
            };
            let Some(best) = dominant else {
                dominant = Some(g);
                continue;
            };
            let Some(ratio) = attempt(ctx.power(best, minus_one).and_then(|r| ctx.multiply(g, r)))?
            else {
                return Ok(None);
            };
            match soften(self.limit(ratio))? {
                Some(Outcome::Value(c)) => total = ctx.add(total, c)?,
                Some(Outcome::PositiveInfinity | Outcome::NegativeInfinity) => {
                    dominant = Some(g);
                    total = one;
                }
                _ => return Ok(None),
            }
        }
        let Some(best) = dominant else {
            return Ok(None);
        };
        if !self.nonzero(total)? {
            return Ok(None);
        }
        Ok(Some(ctx.multiply(total, best)?))
    }

    /// The table: the leading behavior of `named(u, order)` for a real
    /// exp-log `u → ±∞` and a fixed real order (DLMF 5.11, 6.12, 7.12, 8.11,
    /// 9.7, 10.25, 10.30, and 4.13).
    fn special(&mut self, named: Named, arguments: &[Expr]) -> Result<Option<Expr>, Stop> {
        let ctx = self.ctx;
        let (u, order) = match *arguments {
            [u] => (u, None),
            [u, order] => (u, Some(order)),
            _ => return Ok(None),
        };
        if !exp_log(ctx, u)? || !is_real(ctx, u)? {
            return Ok(None);
        }
        if let Some(order) = order
            && (self.mentions(order)?
                || !ctx.facts(order)?.is_finite_scalar()
                || !is_real(ctx, order)?)
        {
            return Ok(None);
        }
        let up = match soften(self.limit(u))? {
            Some(Outcome::PositiveInfinity) => true,
            Some(Outcome::NegativeInfinity) => false,
            _ => return Ok(None),
        };
        let n = |k: i64| ctx.integer(Integer::from_i64(k));
        let ratio = |a: i128, b: i128| -> Result<Expr, Stop> {
            Ok(ctx.rational(Rational::from_i128_ratio(a, b).map_err(verin_kernel::Error::from)?)?)
        };
        let product = |factors: &[Expr]| ctx.construct_builtin(F::Multiply, factors);
        let root = |e: Expr| ctx.construct_builtin(F::Sqrt, &[e]);
        let exp = |e: Expr| ctx.construct_builtin(F::Exp, &[e]);
        let log = |e: Expr| ctx.construct_builtin(F::Log, &[e]);
        let over = |e: Expr| ctx.power(e, n(-1)?);
        let negative = |e: Expr| ctx.multiply(n(-1)?, e);
        let pi = ctx.construct(
            ctx.registry().function("pi").expect("registered constant"),
            &[],
        )?;
        let result = match (named, order) {
            // √(2π/u)·exp(u·log u - u)
            (Named::GammaFunction, None) if up => {
                let exponent = ctx.add(product(&[u, log(u)?])?, negative(u)?)?;
                product(&[root(product(&[n(2)?, pi, over(u)?])?)?, exp(exponent)?])?
            }
            (Named::LogGamma, None) if up => product(&[u, log(u)?])?,
            // log u; (-1)^(k+1)·(k - 1)!/u^k
            (Named::Polygamma, Some(k)) if up => {
                let NodeView::Integer(k) = ctx.view(k)? else {
                    return Ok(None);
                };
                match k.to_i64() {
                    Some(0) => log(u)?,
                    Some(k @ 1..=20) => {
                        let factorial: i64 = (1..k).product();
                        let sign = if k % 2 == 1 { 1 } else { -1 };
                        product(&[n(sign * factorial)?, ctx.power(u, n(-k)?)?])?
                    }
                    _ => return Ok(None),
                }
            }
            // u^(s - 1)·exp(-u), the power written as an exponential.
            (Named::GammaUpper, Some(s)) if up => {
                let power = product(&[ctx.add(s, n(-1)?)?, log(u)?])?;
                product(&[exp(power)?, exp(negative(u)?)?])?
            }
            (Named::ImaginaryErrorFunction, None) => {
                product(&[exp(ctx.power(u, n(2)?)?)?, over(product(&[root(pi)?, u])?)?])?
            }
            (Named::ComplementaryErrorFunction, None) if up => product(&[
                exp(negative(ctx.power(u, n(2)?)?)?)?,
                over(product(&[root(pi)?, u])?)?,
            ])?,
            (Named::ExponentialIntegral, None) => product(&[exp(u)?, over(u)?])?,
            (Named::HyperbolicSineIntegral | Named::HyperbolicCosineIntegral, None) if up => {
                product(&[ratio(1, 2)?, exp(u)?, over(u)?])?
            }
            (Named::HyperbolicSineIntegral, None) => {
                product(&[ratio(1, 2)?, exp(negative(u)?)?, over(u)?])?
            }
            (Named::LogarithmicIntegral, None) if up => product(&[u, over(log(u)?)?])?,
            (Named::AiryAi | Named::AiryBi, None) if up => {
                let grows = named == Named::AiryBi;
                let exponent = product(&[
                    ratio(if grows { 2 } else { -2 }, 3)?,
                    ctx.power(u, ratio(3, 2)?)?,
                ])?;
                product(&[
                    if grows { n(1)? } else { ratio(1, 2)? },
                    over(root(pi)?)?,
                    ctx.power(u, ratio(-1, 4)?)?,
                    exp(exponent)?,
                ])?
            }
            (Named::BesselI, Some(_)) if up => {
                product(&[exp(u)?, over(root(product(&[n(2)?, pi, u])?)?)?])?
            }
            (Named::BesselK, Some(_)) if up => product(&[
                root(product(&[ratio(1, 2)?, pi, over(u)?])?)?,
                exp(negative(u)?)?,
            ])?,
            (Named::LambertW, Some(k))
                if up && matches!(ctx.view(k)?, NodeView::Integer(n) if n.is_zero()) =>
            {
                log(u)?
            }
            (Named::Arsinh | Named::Arcosh, None) if up => log(u)?,
            _ => return Ok(None),
        };
        Ok(Some(result))
    }

    /// Whether a named function (hyperbolic, special, ...) of `y` occurs in
    /// `e`: without one there is nothing to replace.
    pub(crate) fn mentions_named(&mut self, e: Expr) -> Result<bool, Stop> {
        let mut named = NamedFunctions::default();
        let mut seen = verin_kernel::IdSet::default();
        let mut stack = vec![e];
        while let Some(node) = stack.pop() {
            if !seen.insert(node) || !self.mentions(node)? {
                continue;
            }
            if let NodeView::Call { function, .. } = self.ctx.view(node)?
                && named.of(self.ctx, function).is_some()
            {
                return Ok(true);
            }
            super::rewrite::push_children(self.ctx, node, &mut stack)?;
        }
        Ok(false)
    }

    /// `e` with the hyperbolic functions that mention `y` written with
    /// exponentials, which Gruntz's algorithm compares.
    pub(crate) fn hyperbolic_as_exponentials(&mut self, e: Expr) -> Result<Expr, Stop> {
        let ctx = self.ctx;
        let mut named = NamedFunctions::default();
        let mut calls = Vec::new();
        let mut seen = verin_kernel::IdSet::default();
        // Children before their containers.
        let mut stack = vec![(e, false)];
        while let Some((node, done)) = stack.pop() {
            if done {
                calls.push(node);
                continue;
            }
            if !seen.insert(node) || !self.mentions(node)? {
                continue;
            }
            if let NodeView::Call { function, .. } = ctx.view(node)?
                && matches!(
                    named.of(ctx, function),
                    Some(Named::Sinh | Named::Cosh | Named::Tanh)
                )
            {
                stack.push((node, true));
            }
            let mut children = Vec::new();
            super::rewrite::push_children(ctx, node, &mut children)?;
            stack.extend(children.into_iter().map(|child| (child, false)));
        }
        let mut replacements: Vec<(Expr, Expr)> = Vec::with_capacity(calls.len());
        for call in calls {
            let NodeView::Call {
                function,
                arguments: &[u],
            } = ctx.view(call)?
            else {
                continue;
            };
            let head = named.of(ctx, function);
            let u = substitute_exact(ctx, u, &replacements)?;
            let minus_one = ctx.integer(Integer::from_i64(-1))?;
            let grows = ctx.construct_builtin(F::Exp, &[u])?;
            let decays = ctx.construct_builtin(F::Exp, &[ctx.multiply(minus_one, u)?])?;
            let difference = ctx.add(grows, ctx.multiply(minus_one, decays)?)?;
            let sum = ctx.add(grows, decays)?;
            let half =
                ctx.rational(Rational::from_i128_ratio(1, 2).map_err(verin_kernel::Error::from)?)?;
            let value = match head {
                Some(Named::Sinh) => ctx.multiply(half, difference)?,
                Some(Named::Cosh) => ctx.multiply(half, sum)?,
                _ => ctx.multiply(difference, ctx.power(sum, minus_one)?)?,
            };
            replacements.push((call, value));
        }
        if replacements.is_empty() {
            return Ok(e);
        }
        Ok(substitute_exact(ctx, e, &replacements)?)
    }
}
