//! Leading terms in `ω` whose exponents are any real constants, for what the
//! series engine (rational exponents only) can't expand: `ω^(1 - 1/e)`
//! (thesis 8.5) and `ω^(-1) + ω^(-log 3/log 5)` (8.12, from
//! `3^x + 5^x`). Each node reads as `c·ω^e·(1 + O(ω^δ))` with `c` free of
//! `ω` (of a lower comparability class), `e` a real constant, and some
//! constant `δ > 0` (only its existence matters, so it is not kept). Exponents
//! are compared by the sign of their difference, decided exactly or by
//! guaranteed enclosures; equal exponents must be identical, and a
//! cancelling sum, an `exp` of something unbounded in `ω`, or any other
//! function of `ω` leaves the step undecided.

use verin_kernel::{BuiltinFunction, Expr, Integer, NodeView};

use super::Gruntz;
use crate::limit::outcome::{Stop, constant_sign};

/// `coefficient·ω^exponent·(1 + O(ω^δ))` for some `δ > 0`.
#[derive(Clone)]
pub(crate) struct Asymptotic {
    pub(crate) coefficient: Expr,
    pub(crate) exponent: Expr,
}

impl Gruntz<'_, '_> {
    /// The leading term of `f` in `ω` with `log ω = log_omega`, or `None`.
    pub(crate) fn generalized(
        &mut self,
        f: Expr,
        log_omega: Expr,
    ) -> Result<Option<Asymptotic>, Stop> {
        let ctx = self.ctx;
        if !self.contains_omega(f)? {
            return Ok(Some(Asymptotic {
                coefficient: f,
                exponent: ctx.integer(Integer::ZERO)?,
            }));
        }
        if f == self.omega {
            return Ok(Some(Asymptotic {
                coefficient: ctx.integer(Integer::ONE)?,
                exponent: ctx.integer(Integer::ONE)?,
            }));
        }
        let (function, arguments) = match ctx.view(f)? {
            NodeView::Guarded { value, conditions } => {
                for &condition in conditions {
                    let condition = self.without_omega(condition, log_omega)?;
                    self.accept(condition)?;
                }
                return self.generalized(value, log_omega);
            }
            NodeView::Call {
                function,
                arguments,
            } => (function, arguments.to_vec()),
            _ => return Ok(None),
        };
        let is = |b: BuiltinFunction| function == b.id();
        if is(BuiltinFunction::Multiply) {
            let mut total: Option<Asymptotic> = None;
            for &factor in &arguments {
                let Some(next) = self.generalized(factor, log_omega)? else {
                    return Ok(None);
                };
                total = Some(match total {
                    None => next,
                    Some(product) => Asymptotic {
                        coefficient: ctx.multiply(product.coefficient, next.coefficient)?,
                        exponent: ctx.add(product.exponent, next.exponent)?,
                    },
                });
            }
            return Ok(total);
        }
        if is(BuiltinFunction::Add) {
            return self.sum(&arguments, log_omega);
        }
        if is(BuiltinFunction::Power) {
            let (base, power) = (arguments[0], arguments[1]);
            if self.contains_omega(power)? || self.mentions(power)? {
                return Ok(None);
            }
            let Some(inner) = self.generalized(base, log_omega)? else {
                return Ok(None);
            };
            match ctx.view(power)? {
                NodeView::Integer(n) if n.signum() >= 0 => {}
                NodeView::Integer(_) => self.eventually_nonzero(inner.coefficient)?,
                _ if self.sign(inner.coefficient)? == 1 => {}
                _ => return Ok(None),
            }
            return Ok(Some(Asymptotic {
                coefficient: ctx.power(inner.coefficient, power)?,
                exponent: ctx.multiply(inner.exponent, power)?,
            }));
        }
        if is(BuiltinFunction::Exp) {
            let Some(inner) = self.generalized(arguments[0], log_omega)? else {
                return Ok(None);
            };
            return Ok(match self.exponent_sign(inner.exponent)? {
                // u → 0: exp(u) = 1 + O(ω^e).
                Some(1) => Some(Asymptotic {
                    coefficient: ctx.integer(Integer::ONE)?,
                    exponent: ctx.integer(Integer::ZERO)?,
                }),
                // u = c + O(c·ω^δ): exp(u) = exp(c)·(1 + O(ω^δ)) (c of a
                // lower comparability class than ω).
                Some(0) => Some(Asymptotic {
                    coefficient: ctx
                        .construct_builtin(BuiltinFunction::Exp, &[inner.coefficient])?,
                    exponent: inner.exponent,
                }),
                _ => None,
            });
        }
        if is(BuiltinFunction::Log) {
            let Some(inner) = self.generalized(arguments[0], log_omega)? else {
                return Ok(None);
            };
            if self.sign(inner.coefficient)? != 1 {
                return Ok(None);
            }
            // log(c·ω^e·(1 + O(ω^δ))) = log c + e·log ω + O(ω^δ).
            let logarithm = ctx.construct_builtin(BuiltinFunction::Log, &[inner.coefficient])?;
            let coefficient = ctx.add(logarithm, ctx.multiply(inner.exponent, log_omega)?)?;
            if is_zero(self, coefficient)? || self.sign(coefficient)? == 0 {
                return Ok(None);
            }
            return Ok(Some(Asymptotic {
                coefficient,
                exponent: ctx.integer(Integer::ZERO)?,
            }));
        }
        Ok(None)
    }

    /// A sum: the terms of least exponent, which must not cancel.
    fn sum(&mut self, terms: &[Expr], log_omega: Expr) -> Result<Option<Asymptotic>, Stop> {
        let ctx = self.ctx;
        let mut parts = Vec::with_capacity(terms.len());
        for &term in terms {
            let Some(part) = self.generalized(term, log_omega)? else {
                return Ok(None);
            };
            parts.push(part);
        }
        let mut least = parts[0].exponent;
        for part in &parts[1..] {
            match self.compare_exponents(part.exponent, least)? {
                Some(-1) => least = part.exponent,
                Some(_) => {}
                None => return Ok(None),
            }
        }
        // The other terms' exponents are strictly larger: they are the
        // `O(ω^δ)` part.
        let mut leading = Vec::new();
        for part in &parts {
            if self.compare_exponents(part.exponent, least)? == Some(0) {
                leading.push(part.coefficient);
            }
        }
        let coefficient = match leading.as_slice() {
            [single] => *single,
            _ => {
                let total = ctx.construct_builtin(BuiltinFunction::Add, &leading)?;
                if is_zero(self, total)? || self.sign(total)? == 0 {
                    return Ok(None);
                }
                total
            }
        };
        Ok(Some(Asymptotic {
            coefficient,
            exponent: least,
        }))
    }

    /// The sign of `a - b` for constant exponents: `Some(0)` only when the
    /// difference is exactly zero; `None` when it can't be decided.
    fn compare_exponents(&mut self, a: Expr, b: Expr) -> Result<Option<i8>, Stop> {
        let ctx = self.ctx;
        let minus = ctx.multiply(ctx.integer(Integer::from_i64(-1))?, b)?;
        let difference = ctx.add(a, minus)?;
        if is_zero(self, difference)? {
            return Ok(Some(0));
        }
        self.exponent_sign(difference)
            .map(|sign| sign.filter(|&s| s != 0))
    }

    /// The sign of a constant exponent; `None` for an exponent that
    /// mentions the variable or whose sign is unknown.
    fn exponent_sign(&mut self, e: Expr) -> Result<Option<i8>, Stop> {
        if is_zero(self, e)? {
            return Ok(Some(0));
        }
        if self.mentions(e)? || self.contains_omega(e)? {
            return Ok(None);
        }
        match constant_sign(self.ctx, e) {
            Ok(sign) => Ok(Some(sign)),
            Err(Stop::Error(error)) => Err(Stop::Error(error)),
            Err(_) => Ok(None),
        }
    }

    /// Whether `e` mentions `ω`.
    pub(super) fn contains_omega(&self, e: Expr) -> Result<bool, Stop> {
        let mut seen = verin_kernel::IdSet::default();
        let mut stack = vec![e];
        while let Some(node) = stack.pop() {
            if node == self.omega {
                return Ok(true);
            }
            if !seen.insert(node) {
                continue;
            }
            super::rewrite::push_children(self.ctx, node, &mut stack)?;
        }
        Ok(false)
    }
}

fn is_zero(gruntz: &Gruntz<'_, '_>, e: Expr) -> Result<bool, Stop> {
    Ok(matches!(gruntz.ctx.view(e)?, NodeView::Integer(n) if n.signum() == 0))
}
