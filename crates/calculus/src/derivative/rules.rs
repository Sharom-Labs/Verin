//! The rules for powers and the elementary functions (chain rule).
//!
//! | Input | Derivative |
//! |---|---|
//! | `b^w`, `w` without the variable | `w · b^(w - 1) · b′` |
//! | `b^w`, `b` without the variable | `b^w · log(b) · w′` |
//! | `b^w` | `b^w · (w′ · log(b) + w · b′ · b^-1)` |
//! | `exp(u)` | `exp(u) · u′` |
//! | `log(u)` | `u^-1 · u′` |
//! | `sin(u)` | `cos(u) · u′` |
//! | `cos(u)` | `-sin(u) · u′` |
//! | `tan(u)` | `(1 + tan(u)^2) · u′` |
//!
//! Quotients are products with negative powers, `sqrt` is a power, and `E`
//! and `pi` are constants, so no other rule is needed. `log(u)`, a power
//! with a constant exponent that is not an integer, and a power with both
//! parts varying hold off the cut of `log` only (see [`super::cuts`]).

use verin_kernel::{BuiltinFunction, Error, Expr, FunctionId, Integer};

use super::Differentiator;

/// The elementary functions with a rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Elementary {
    Exp,
    Log,
    Sin,
    Cos,
    Tan,
}

impl Elementary {
    pub(crate) fn of(function: FunctionId) -> Option<Elementary> {
        [
            (BuiltinFunction::Exp, Elementary::Exp),
            (BuiltinFunction::Log, Elementary::Log),
            (BuiltinFunction::Sin, Elementary::Sin),
            (BuiltinFunction::Cos, Elementary::Cos),
            (BuiltinFunction::Tan, Elementary::Tan),
        ]
        .into_iter()
        .find(|(builtin, _)| builtin.id() == function)
        .map(|(_, elementary)| elementary)
    }
}

impl Differentiator<'_, '_> {
    fn integer(&self, value: i64) -> Result<Expr, Error> {
        self.ctx.integer(Integer::from_i64(value))
    }

    /// `b^w` (the node `e`).
    pub(super) fn power(&mut self, e: Expr, base: Expr, exponent: Expr) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let base_varies = self.mentions(base)?;
        let exponent_varies = self.mentions(exponent)?;
        if !exponent_varies {
            let base_derivative = self.node(base)?;
            if base_derivative == self.zero {
                self.definedness.add_term(ctx, e)?;
                return Ok(self.zero);
            }
            self.constant_exponent_cut(base, exponent)?;
            let lowered = ctx.add(exponent, self.integer(-1)?)?;
            let power = ctx.power(base, lowered)?;
            return self.multiply(&[exponent, power, base_derivative]);
        }
        let exponent_derivative = self.node(exponent)?;
        let logarithm = ctx.construct_builtin(BuiltinFunction::Log, &[base])?;
        if !base_varies {
            self.cite("Verin.Rules.derivativeConstantBase");
            if exponent_derivative == self.zero {
                self.definedness.add_term(ctx, e)?;
                return Ok(self.zero);
            }
            return self.multiply(&[e, logarithm, exponent_derivative]);
        }
        let base_derivative = self.node(base)?;
        let cut = self.off_cut(base, base)?;
        self.cite(match cut {
            super::cuts::Cut::RealPath => "Verin.Rules.derivativePowerRealPath",
            _ => "Verin.Rules.derivativePowerSlitPlane",
        });
        let from_exponent = self.multiply(&[exponent_derivative, logarithm])?;
        let from_base = if base == exponent {
            // Cancel u/u before building the sum. Its domain belongs to
            // the derivative, not to an intermediate term whose guard
            // would cause every enclosing call to rebuild its siblings.
            self.definedness.require_nonzero(ctx, base)?;
            base_derivative
        } else {
            let reciprocal = ctx.power(base, self.integer(-1)?)?;
            // Keep a cancellation's guard as a derivative requirement.
            // Feeding it back into every enclosing product would rebuild
            // the entire differentiated exponent under that guard.
            let term = self.multiply(&[exponent, base_derivative, reciprocal])?;
            super::strip(ctx, &mut self.definedness, term)?
        };
        let inner = self.add(&[from_exponent, from_base])?;
        self.multiply(&[e, inner])
    }

    /// `f(u)` (the node `e`) by the chain rule.
    pub(super) fn elementary(
        &mut self,
        e: Expr,
        function: Elementary,
        argument: Expr,
    ) -> Result<Expr, Error> {
        // Multiplication is flat. Building every partial product of a long
        // composition retains a quadratic number of factors in the store.
        if matches!(
            function,
            Elementary::Sin | Elementary::Cos | Elementary::Exp
        ) && argument != self.current_variable()
            && let verin_kernel::NodeView::Call { function: f, .. } = self.ctx.view(argument)?
            && Elementary::of(f) == Some(function)
        {
            return self.composition(e, function);
        }
        let inner = self.node(argument)?;
        if inner == self.zero {
            self.definedness.add_term(self.ctx, e)?;
            return Ok(self.zero);
        }
        let ctx = self.ctx;
        let real_log = function == Elementary::Log
            && self.off_cut(argument, argument)? == super::cuts::Cut::RealPath;
        self.cite(match function {
            Elementary::Exp => "Verin.Rules.derivativeExp",
            Elementary::Log if real_log => "Verin.Rules.derivativeLogRealPath",
            Elementary::Log => "Verin.Rules.derivativeLogSlitPlane",
            Elementary::Sin => "Verin.Rules.derivativeSin",
            Elementary::Cos => "Verin.Rules.derivativeCos",
            Elementary::Tan => "Verin.Rules.derivativeTan",
        });
        let outer = match function {
            Elementary::Exp => e,
            Elementary::Log => ctx.power(argument, self.integer(-1)?)?,
            Elementary::Sin => ctx.construct_builtin(BuiltinFunction::Cos, &[argument])?,
            Elementary::Cos => {
                let sine = ctx.construct_builtin(BuiltinFunction::Sin, &[argument])?;
                return self.multiply(&[self.integer(-1)?, sine, inner]);
            }
            Elementary::Tan => {
                let square = ctx.power(e, self.integer(2)?)?;
                ctx.add(self.one, square)?
            }
        };
        self.multiply(&[outer, inner])
    }

    fn composition(&mut self, e: Expr, function: Elementary) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let mut current = e;
        let mut layers = Vec::new();
        while current != self.current_variable()
            && !self.memo.contains_key(&current)
            && let verin_kernel::NodeView::Call {
                function: f,
                arguments: &[argument],
            } = ctx.view(current)?
            && Elementary::of(f) == Some(function)
        {
            ctx.check()?;
            layers.push((current, argument));
            current = argument;
        }
        let inner = self.node(current)?;
        if inner == self.zero {
            self.definedness.add_term(ctx, e)?;
            return Ok(self.zero);
        }
        self.cite(match function {
            Elementary::Sin => "Verin.Rules.derivativeSin",
            Elementary::Cos => "Verin.Rules.derivativeCos",
            Elementary::Exp => "Verin.Rules.derivativeExp",
            _ => unreachable!(),
        });
        let mut factors = Vec::with_capacity(layers.len() + 2);
        if function == Elementary::Cos && !layers.len().is_multiple_of(2) {
            factors.push(self.integer(-1)?);
        }
        for (value, argument) in layers.into_iter().rev() {
            factors.push(match function {
                Elementary::Sin => ctx.construct_builtin(BuiltinFunction::Cos, &[argument])?,
                Elementary::Cos => ctx.construct_builtin(BuiltinFunction::Sin, &[argument])?,
                Elementary::Exp => value,
                _ => unreachable!(),
            });
        }
        factors.push(inner);
        self.multiply(&factors)
    }
}
