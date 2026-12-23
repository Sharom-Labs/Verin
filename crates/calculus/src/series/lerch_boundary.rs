//! Left germ of Lerch at the endpoint z=1. In the log coordinate the
//! Mellin expansion separates one singular power from an analytic sum.

use verin_kernel::{BuiltinFunction as B, Error, Expr, Integer, Rational};

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use crate::derivative::named::Named;

impl Expander<'_, '_> {
    pub(super) fn lerch_at_one(
        &mut self,
        e: Expr,
        [z, s, a]: [Expr; 3],
        bound: Bound,
    ) -> Result<Series, Error> {
        if !self.place.one_sided() {
            return Err(self.no_rule(e));
        }
        let (Coefficient::Rational(order), Coefficient::Rational(shift)) =
            (self.arithmetic.read(s)?, self.arithmetic.read(a)?)
        else {
            return Err(self.no_rule(e));
        };
        if shift.signum() <= 0 {
            return Err(self.no_rule(e));
        }
        let ctx = self.ctx;
        let int = |n| ctx.integer(Integer::from_i64(n));
        let minus = int(-1)?;
        let u = ctx.construct_builtin(B::Log, &[z])?;
        let t = ctx.multiply(minus, u)?;
        let probe = self.with_valuation(t, Bound::new(0, 1))?;
        let v = probe
            .valuation()
            .filter(|&v| v > 0)
            .ok_or_else(|| self.no_rule(e))?;
        if probe.logs != 0
            || probe.coefficient_logs != 0
            || !self.arithmetic.is_positive(&probe.coefficients[0])?
        {
            return Err(self.no_rule(e));
        }
        let count = (bound.units(probe.denominator) - 1).div_euclid(v);
        if count > 64 {
            return Err(self.no_rule(e));
        }
        let s_minus_one = ctx.add(s, minus)?;
        let integer = if order.is_integer() && order.signum() > 0 {
            // Positive integer m has a collision of the Mellin residues
            // at k=m-1; combine them rather than evaluating either pole.
            Some(order.numerator().to_i64().ok_or_else(|| self.no_rule(e))?)
        } else {
            None
        };
        let mut coefficient = Vec::new();
        let mut factorial = Integer::ONE;
        for k in 0..=count {
            ctx.check()?;
            if k > 0 {
                factorial = factorial.multiply(&Integer::from_i64(k), ctx.run())?;
            }
            let value = if integer == Some(k + 1) {
                let zero = int(0)?;
                let at_m = Named::Polygamma.call(ctx, &[s, zero])?;
                let at_a = Named::Polygamma.call(ctx, &[a, zero])?;
                let logarithm = ctx.construct_builtin(B::Log, &[t])?;
                ctx.add(at_m, ctx.multiply(minus, ctx.add(at_a, logarithm)?)?)?
            } else {
                let shifted = ctx.add(s, int(-k)?)?;
                Named::ZetaFunction.call(ctx, &[shifted, a])?
            };
            let scale = ctx.rational(Rational::new(Integer::ONE, factorial.clone(), ctx.run())?)?;
            coefficient.push(ctx.multiply(value, scale)?);
        }
        let mut polynomial = int(0)?;
        for c in coefficient.into_iter().rev() {
            polynomial = ctx.add(c, ctx.multiply(u, polynomial)?)?;
        }
        if integer.is_none() {
            let shape = ctx.multiply(minus, s_minus_one)?;
            let gamma = Named::GammaFunction.call(ctx, &[shape])?;
            let singular = ctx.multiply(gamma, ctx.power(t, s_minus_one)?)?;
            polynomial = ctx.add(polynomial, singular)?;
        }
        let scale = ctx.power(z, ctx.multiply(minus, a)?)?;
        let finite = self.expand(ctx.multiply(scale, polynomial)?, bound)?;
        let next_index = (count + 1).max(0);
        let next = next_index.checked_mul(v).ok_or_else(|| self.no_rule(e))?;
        // If the first omitted term is the logarithmic resonance, its
        // remainder bound must remember the logarithmic factor.
        let logarithmic = integer.is_some_and(|m| m - 1 == next_index);
        let remainder = Series {
            denominator: probe.denominator,
            start: next,
            order: next,
            coefficients: Vec::new(),
            logs: u32::from(logarithmic),
            coefficient_logs: 0,
        };
        Ok(Series::add(&self.arithmetic, &finite, &remainder)?.truncated_to(bound))
    }
}
