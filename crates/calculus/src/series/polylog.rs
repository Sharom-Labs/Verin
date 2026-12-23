//! Polylogarithm Taylor jets on the disk and left-hand germs at one.

use verin_kernel::{BuiltinFunction, Error, Expr, Integer, NodeView, Rational};

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use crate::derivative::named::Named;

impl Expander<'_, '_> {
    pub(super) fn polylog_series(
        &mut self,
        e: Expr,
        z: Expr,
        s: Expr,
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let int = |n| ctx.integer(Integer::from_i64(n));
        let leading = self.expand(z, Bound::new(0, 1))?;
        let center = self.constant_part(&leading, "polylog")?;
        if center.is_zero() {
            let probe = self.with_valuation(z, bound)?;
            let Some(v) = probe.valuation().filter(|v| *v > 0) else {
                if probe.is_zero_exactly() {
                    return Ok(Series::constant(Coefficient::zero()));
                }
                return Err(self.no_rule(e));
            };
            let order = self.expand(s, Bound::new(0, 1))?;
            if order.valuation().is_some_and(|v| v < 0)
                || order.logs != 0
                || order.coefficient_logs != 0
                || probe.logs != 0
                || probe.coefficient_logs != 0
            {
                return Err(self.no_rule(e));
            }
            let count = (bound.units(probe.denominator) - 1)
                .div_euclid(v)
                .clamp(0, 257);
            if count > 256 {
                return Err(self.no_rule(e));
            }
            let negative = ctx.multiply(int(-1)?, s)?;
            let mut polynomial = int(0)?;
            for k in (1..=count).rev() {
                ctx.check()?;
                polynomial =
                    ctx.multiply(z, ctx.add(ctx.power(int(k)?, negative)?, polynomial)?)?;
            }
            let finite = self.expand(polynomial, bound)?;
            let remainder = Series {
                denominator: probe.denominator,
                start: (count + 1) * v,
                order: (count + 1) * v,
                coefficients: Vec::new(),
                logs: 0,
                coefficient_logs: 0,
            };
            self.cite("Verin.Rules.derivativePolylogAtZero");
            return Ok(Series::add(&self.arithmetic, &finite, &remainder)?.truncated_to(bound));
        }
        let n = match ctx.view(s)? {
            NodeView::Integer(s) => s.to_i64().filter(|n| (1..=16).contains(n)),
            _ => None,
        };
        let Some(n) = n.filter(|_| center.is_one()) else {
            let Coefficient::Rational(point) = center else {
                return Err(self.no_rule(e));
            };
            if point <= Rational::ONE.negate() || point > Rational::ONE {
                return Err(self.no_rule(e));
            }
            // Li_s(z) = z Φ(z,s,1), first on the defining disk. Use
            // the same analytic and Mellin jets without duplicating
            // their path guards or fractional remainder arithmetic.
            let lerch = Named::Lerch.call(ctx, &[z, s, int(1)?])?;
            return self.expand(ctx.multiply(z, lerch)?, bound);
        };
        if !self.place.one_sided() {
            return Err(self.no_rule(e));
        }
        let delta = ctx.add(int(1)?, ctx.multiply(int(-1)?, z)?)?;
        let probe = self.with_valuation(delta, bound)?;
        let Some(v) = probe.valuation().filter(|v| *v > 0) else {
            return Err(self.no_rule(e));
        };
        if probe.logs != 0
            || probe.coefficient_logs != 0
            || !self.arithmetic.is_positive(&probe.coefficients[0])?
        {
            return Err(self.no_rule(e));
        }
        let log_delta = ctx.construct_builtin(BuiltinFunction::Log, &[delta])?;
        if n == 1 {
            return self.expand(ctx.multiply(int(-1)?, log_delta)?, bound);
        }
        let count = (bound.units(probe.denominator) - 1).div_euclid(v).max(0);
        if count > 128 {
            return Err(self.no_rule(e));
        }
        let mut constant = vec![Coefficient::zero(); count as usize + 1];
        let mut log = constant.clone();
        log[0] = Coefficient::integer(-1);
        let minus = Coefficient::integer(-1);
        let a = &self.arithmetic;
        for order in 2..=n {
            let mut sum_plain = Coefficient::zero();
            let mut sum_log = Coefficient::zero();
            let (mut prev_a, mut prev_b) = (constant[0].clone(), log[0].clone());
            constant[0] = a.read(Named::ZetaFunction.call(ctx, &[int(order)?])?)?;
            log[0] = Coefficient::zero();
            for k in 1..=count {
                ctx.check()?;
                let i = k as usize;
                sum_plain = a.add(&sum_plain, &prev_a)?;
                sum_log = a.add(&sum_log, &prev_b)?;
                let b = a.divide_integer(&a.multiply(&minus, &sum_log)?, k)?;
                let a_k = a.divide_integer(&a.multiply(&minus, &a.add(&sum_plain, &b)?)?, k)?;
                (prev_a, prev_b) = (
                    std::mem::replace(&mut constant[i], a_k),
                    std::mem::replace(&mut log[i], b),
                );
            }
        }
        let mut polynomial = int(0)?;
        for (plain, ln) in constant.iter().zip(&log).rev() {
            let coefficient =
                ctx.add(a.to_expr(plain)?, ctx.multiply(log_delta, a.to_expr(ln)?)?)?;
            polynomial = ctx.add(coefficient, ctx.multiply(delta, polynomial)?)?;
        }
        let finite = self.expand(polynomial, bound)?;
        // At n=2 the first omitted term can already be logarithmic. The
        // log degree cannot increase in further integrations.
        let remainder = Series {
            denominator: probe.denominator,
            start: (count + 1) * v,
            order: (count + 1) * v,
            coefficients: Vec::new(),
            logs: 1,
            coefficient_logs: 0,
        };
        self.cite("Verin.Rules.derivativePolylog");
        Ok(Series::add(&self.arithmetic, &finite, &remainder)?.truncated_to(bound))
    }
}
