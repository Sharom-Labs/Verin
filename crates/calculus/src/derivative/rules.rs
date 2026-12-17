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

use cedar_kernel::{BuiltinFunction, Error, Expr, FunctionId, Integer};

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
            if self.cites.is_some() {
                self.cite(match ctx.view(exponent)? {
                    cedar_kernel::NodeView::Integer(n) if !n.is_negative() => {
                        "Cedar.Rules.derivativeNaturalPower"
                    }
                    _ => "Cedar.Rules.derivativeConstantExponent",
                });
            }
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
            self.cite("Cedar.Rules.derivativeConstantBase");
            if exponent_derivative == self.zero {
                self.definedness.add_term(ctx, e)?;
                return Ok(self.zero);
            }
            return self.multiply(&[e, logarithm, exponent_derivative]);
        }
        let base_derivative = self.node(base)?;
        // The guard (or a positive base) is the slit-plane hypothesis; a
        // real path has no theorem of that form yet.
        let cut = self.off_cut(base, base)?;
        self.cite(match cut {
            super::cuts::Cut::RealPath => "Cedar.Rules.derivativePower",
            _ => "Cedar.Rules.derivativePowerSlitPlane",
        });
        let reciprocal = ctx.power(base, self.integer(-1)?)?;
        let from_exponent = self.multiply(&[exponent_derivative, logarithm])?;
        let from_base = self.multiply(&[exponent, base_derivative, reciprocal])?;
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
        let inner = self.node(argument)?;
        if inner == self.zero {
            self.definedness.add_term(self.ctx, e)?;
            return Ok(self.zero);
        }
        let ctx = self.ctx;
        if function == Elementary::Log {
            self.off_cut(argument, argument)?;
        }
        self.cite(match function {
            Elementary::Exp => "Cedar.Rules.derivativeExp",
            Elementary::Log => "Cedar.Rules.derivativeLog",
            Elementary::Sin => "Cedar.Rules.derivativeSin",
            Elementary::Cos => "Cedar.Rules.derivativeCos",
            Elementary::Tan => "Cedar.Rules.derivativeTan",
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
}
