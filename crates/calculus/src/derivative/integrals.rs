//! The real principal values and complex branches have different guards.
use verin_kernel::{BuiltinFunction as B, Error, Expr, FactBits, Integer};

use super::{Differentiator, named::Named};

impl Differentiator<'_, '_> {
    pub(super) fn exponential_or_logarithmic_integral(
        &mut self,
        e: Expr,
        function: Named,
        u: Expr,
    ) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let du = self.node(u)?;
        if du == self.zero {
            self.definedness.add_term(ctx, e)?;
            return Ok(self.zero);
        }
        let real = self.real_path(u)?;
        if !real {
            self.require_slit_plane(u)?;
        }
        let inverse = ctx.integer(Integer::from_i64(-1))?;
        match function {
            Named::ExponentialIntegral => {
                if real {
                    self.definedness.require_nonzero(ctx, u)?;
                    self.cite("Verin.Rules.derivativeExponentialIntegralRealPath");
                } else {
                    self.cite("Verin.Rules.derivativeExponentialIntegralOffCut");
                }
                let exp = ctx.construct_builtin(B::Exp, &[u])?;
                self.multiply(&[exp, ctx.power(u, inverse)?, du])
            }
            Named::LogarithmicIntegral => {
                let log = ctx.construct_builtin(B::Log, &[u])?;
                if real {
                    if !ctx.facts(u)?.bits.contains(FactBits::POSITIVE) {
                        let positive = ctx.construct_builtin(B::Greater, &[u, self.zero])?;
                        self.definedness.add_conditions(&[positive]);
                    }
                    self.definedness
                        .require_nonzero(ctx, ctx.add(u, inverse)?)?;
                    self.cite("Verin.Rules.derivativeLogarithmicIntegralRealPath");
                } else {
                    // Even when u is known positive, log(u) may touch the Ei cut.
                    self.require_slit_plane(log)?;
                    self.cite("Verin.Rules.derivativeLogarithmicIntegralOffCut");
                }
                self.multiply(&[ctx.power(log, inverse)?, du])
            }
            _ => unreachable!("called only for Ei and li"),
        }
    }
}
