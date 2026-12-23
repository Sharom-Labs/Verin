//! Taylor jets of the real Lambert inverse at regular points.

use verin_kernel::{BuiltinFunction, Error, Expr, Integer, Rational};

use crate::{
    derivative::named::Named,
    series::{
        coefficient::Coefficient,
        expand::Expander,
        truncated::{Bound, Series},
    },
};

impl Expander<'_, '_> {
    pub(super) fn lambert_regular(
        &mut self,
        e: Expr,
        z: Expr,
        center: &Coefficient,
        branch: i64,
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let int = |n| ctx.integer(Integer::from_i64(n));
        let center = self.arithmetic.to_expr(center)?;
        let w = Named::LambertW.call(ctx, &[center, int(branch)?])?;
        let delta = ctx.add(z, ctx.multiply(int(-1)?, center)?)?;
        let probe = self.with_valuation(delta, Bound::new(0, 1))?;
        if probe.is_zero_exactly() {
            return Ok(Series::constant(self.arithmetic.read(w)?));
        }
        let v = probe
            .valuation()
            .filter(|v| *v > 0)
            .ok_or_else(|| self.no_rule(e))?;
        if probe.logs != 0 || probe.coefficient_logs != 0 {
            return Err(self.no_rule(e));
        }
        let count = (bound.units(probe.denominator) - 1).div_euclid(v).max(0);
        if count > 24 {
            return Err(self.no_rule(e));
        }
        let one_plus_w = ctx.add(int(1)?, w)?;
        let mut coefficients = vec![w];
        // W^(n) = exp(−nW) P_n(W)/(1+W)^(2n−1); differentiating with
        // d/dz = exp(−W)/(1+W) d/dW generates the integer polynomials.
        let mut p = vec![Integer::ONE];
        let mut factorial = Integer::ONE;
        for n in 1..=count {
            ctx.check()?;
            factorial = factorial.multiply(&Integer::from_i64(n), ctx.run())?;
            let mut value = int(0)?;
            for c in p.iter().rev() {
                value = ctx.add(ctx.integer(c.clone())?, ctx.multiply(w, value)?)?;
            }
            let exp = ctx.construct_builtin(BuiltinFunction::Exp, &[ctx.multiply(int(-n)?, w)?])?;
            let inverse = ctx.power(one_plus_w, int(1 - 2 * n)?)?;
            let scale = ctx.rational(Rational::new(Integer::ONE, factorial.clone(), ctx.run())?)?;
            let term = ctx.multiply(ctx.multiply(value, exp)?, ctx.multiply(inverse, scale)?)?;
            coefficients.push(term);
            if n < count {
                // P_(n+1) = (1+w)P'_n − [(3n−1)+nw]P_n.
                let mut next = vec![Integer::ZERO; p.len() + 1];
                for (k, c) in p.iter().enumerate() {
                    ctx.check()?;
                    let degree = k as i64;
                    let term = c.multiply(&Integer::from_i64(1 + degree - 3 * n), ctx.run())?;
                    next[k] = next[k].add(&term);
                    let term = c.multiply(&Integer::from_i64(-n), ctx.run())?;
                    next[k + 1] = next[k + 1].add(&term);
                    if k > 0 {
                        let term = c.multiply(&Integer::from_i64(degree), ctx.run())?;
                        next[k - 1] = next[k - 1].add(&term);
                    }
                }
                p = next;
            }
        }
        let mut polynomial = int(0)?;
        for c in coefficients.into_iter().rev() {
            polynomial = ctx.add(c, ctx.multiply(delta, polynomial)?)?;
        }
        let finite = self.expand(polynomial, bound)?;
        let tail = (count + 1).checked_mul(v).ok_or_else(|| self.no_rule(e))?;
        let remainder = Series {
            denominator: probe.denominator,
            start: tail,
            order: tail,
            coefficients: Vec::new(),
            logs: 0,
            coefficient_logs: 0,
        };
        Ok(Series::add(&self.arithmetic, &finite, &remainder)?.truncated_to(bound))
    }
}
