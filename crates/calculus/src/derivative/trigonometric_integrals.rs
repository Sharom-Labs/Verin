//! Chain rules of the sine and cosine integrals.
use verin_kernel::{BuiltinFunction as B, Error, Expr, FactBits, Integer};

use super::{Differentiator, named::Named};

impl Differentiator<'_, '_> {
    pub(super) fn trigonometric_integral(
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
        let bits = ctx.facts(u)?.bits;
        let entire = matches!(
            function,
            Named::SineIntegral | Named::HyperbolicSineIntegral
        );
        if entire && bits.contains(FactBits::ZERO) {
            return Ok(du);
        }
        let real = !entire && self.real_path(u)?;
        let outer = match function {
            Named::SineIntegral => ctx.construct_builtin(B::Sin, &[u])?,
            Named::CosineIntegral => ctx.construct_builtin(B::Cos, &[u])?,
            Named::HyperbolicSineIntegral => Named::Sinh.call(ctx, &[u])?,
            Named::HyperbolicCosineIntegral => Named::Cosh.call(ctx, &[u])?,
            _ => unreachable!("called only for Si, Ci, Shi and Chi"),
        };
        let inverse = ctx.integer(Integer::from_i64(-1))?;
        let slope = self.multiply(&[outer, ctx.power(u, inverse)?])?;
        self.cite(match function {
            Named::SineIntegral => "Verin.Rules.derivativeSineIntegral",
            Named::HyperbolicSineIntegral => "Verin.Rules.derivativeHyperbolicSineIntegral",
            Named::CosineIntegral if real => "Verin.Rules.derivativeCosineIntegralRealPath",
            Named::CosineIntegral => "Verin.Rules.derivativeCosineIntegralOffCut",
            Named::HyperbolicCosineIntegral if real => {
                "Verin.Rules.derivativeHyperbolicCosineIntegralRealPath"
            }
            Named::HyperbolicCosineIntegral => {
                "Verin.Rules.derivativeHyperbolicCosineIntegralOffCut"
            }
            _ => unreachable!(),
        });
        if entire {
            if bits.contains(FactBits::NONZERO | FactBits::POSITIVE | FactBits::NEGATIVE) {
                return self.multiply(&[slope, du]);
            }
            // The removable value is one at zero, not a restriction on the
            // derivative's domain. Keep the quotient in the other branch.
            let at_origin = ctx.construct_builtin(B::Equal, &[u, self.zero])?;
            let otherwise = ctx.construct_builtin(B::True, &[])?;
            let branch = self.multiply(&[slope, du])?;
            return ctx.construct_builtin(B::Piecewise, &[du, at_origin, branch, otherwise]);
        }
        if real {
            self.definedness.require_nonzero(ctx, u)?;
        } else {
            self.require_slit_plane(u)?;
        }
        self.multiply(&[slope, du])
    }
}
