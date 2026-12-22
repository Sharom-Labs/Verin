//! Riemann and Hurwitz zeta germs at regular centers and at the simple pole.

use verin_kernel::{BuiltinFunction, Error, Expr, Integer, Rational};

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use crate::derivative::named::Named;

impl Expander<'_, '_> {
    pub(super) fn zeta_series(
        &mut self,
        e: Expr,
        args: &[Expr],
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let order = args[0];
        let shift = if let [_, a] = args {
            if self.mentions(*a)? || !self.arithmetic.is_positive(&self.arithmetic.read(*a)?)? {
                return Err(self.no_rule(e));
            }
            Some(*a)
        } else {
            None
        };
        let inner = self.expand(order, Bound::new(0, 1))?;
        let Coefficient::Rational(center) = self.constant_part(&inner, "zeta_function")? else {
            return Err(self.no_rule(e));
        };
        let int = |n| ctx.integer(Integer::from_i64(n));
        if center == Rational::ONE {
            let offset = ctx.add(order, int(-1)?)?;
            let probe = self.with_valuation(offset, bound)?;
            let v = probe
                .valuation()
                .filter(|v| *v > 0)
                .ok_or_else(|| self.no_rule(e))?;
            let singular = self.expand(ctx.power(offset, int(-1)?)?, bound)?;
            let a = shift.unwrap_or(int(1)?);
            let constant = ctx.multiply(int(-1)?, Named::Polygamma.call(ctx, &[a, int(0)?])?)?;
            let germ = Series {
                denominator: probe.denominator,
                start: 0,
                coefficients: vec![self.arithmetic.read(constant)?],
                order: v,
                logs: 0,
                coefficient_logs: 0,
            };
            if v < bound.units(probe.denominator) {
                return Err(self.no_rule(e));
            }
            if shift.is_none() {
                self.cite("Verin.Rules.zetaLaurentConstantAtOne");
            }
            return Ok(Series::add(&self.arithmetic, &singular, &germ)?.truncated_to(bound));
        }
        let inner = self.expand(
            order,
            if bound.numerator < 0 {
                Bound::new(0, 1)
            } else {
                bound
            },
        )?;
        if inner.logs != 0 || inner.coefficient_logs != 0 {
            return Err(self.no_rule(e));
        }
        let (_, delta) = self.split_constant(inner, "zeta_function")?;
        let valuation = delta.valuation().unwrap_or(delta.order);
        let count = if delta.is_zero_exactly() {
            0
        } else {
            (bound.units(delta.denominator) - 1)
                .div_euclid(valuation)
                .max(0)
        };
        let at_zero = center.is_zero();
        let at = ctx.rational(center)?;
        let mut values = vec![at];
        values.extend(shift);
        let function = ctx
            .registry()
            .function("zeta_function")
            .expect("registered zeta");
        let mut formal = ctx.function_value(function)?;
        let mut factorial = Integer::ONE;
        let mut coefficients = vec![self.arithmetic.read(ctx.construct(function, &values)?)?];
        for k in 1..=count {
            ctx.check()?;
            factorial = factorial.multiply(&Integer::from_i64(k), ctx.run())?;
            formal = verin_sets::derivative_of::build(ctx, formal, 1)?;
            let derivative = if k == 1 && at_zero {
                let pi = ctx.registry().function("pi").expect("registered pi");
                let two = int(2)?;
                let half = Rational::from_i128_ratio(1, 2)?;
                let minus_half = ctx.rational(Rational::from_i128_ratio(-1, 2)?)?;
                let times_log = |value| {
                    ctx.multiply(
                        minus_half,
                        ctx.construct_builtin(BuiltinFunction::Log, &[value])?,
                    )
                };
                if shift == Some(ctx.rational(half)?) {
                    // The odd-integer Dirichlet series gives ζ(s, 1/2) = (2^s − 1)ζ(s).
                    times_log(two)?
                } else {
                    let normalization = times_log(ctx.multiply(two, ctx.construct(pi, &[])?)?)?;
                    if let Some(a) = shift {
                        ctx.add(Named::LogGamma.call(ctx, &[a])?, normalization)?
                    } else {
                        self.cite("Verin.Rules.zetaSlopeAtZero");
                        normalization
                    }
                }
            } else {
                ctx.apply(formal, &values)?
            };
            let scale = Rational::new(Integer::ONE, factorial.clone(), ctx.run())?;
            coefficients.push(self.arithmetic.multiply(
                &self.arithmetic.read(derivative)?,
                &Coefficient::Rational(scale),
            )?);
        }
        if shift.is_none() {
            self.cite("Verin.Rules.derivativeRiemannZeta");
        }
        let a = &self.arithmetic;
        let mut series = Series::constant(Coefficient::zero());
        for coefficient in coefficients.into_iter().rev() {
            let next = Series::multiply(a, &delta, &series)?.truncated_to(bound);
            series = Series::add(a, &next, &Series::constant(coefficient))?;
        }
        if !delta.is_zero_exactly() {
            let order = (count + 1) * valuation;
            series = Series::add(
                a,
                &series,
                &Series {
                    denominator: delta.denominator,
                    start: order,
                    order,
                    coefficients: Vec::new(),
                    logs: 0,
                    coefficient_logs: 0,
                },
            )?;
        }
        Ok(series.truncated_to(bound))
    }
}
