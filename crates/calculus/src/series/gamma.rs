//! Local Taylor jets of the complete gamma family, and recurrence across
//! meromorphic poles. The logarithm is never continued across its slit.

use verin_kernel::{Error, Expr, Integer, NodeView, Rational};

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use crate::derivative::named::Named;

impl Expander<'_, '_> {
    pub(super) fn complete_gamma_series(
        &mut self,
        e: Expr,
        head: Named,
        args: &[Expr],
        bound: Bound,
    ) -> Result<Series, Error> {
        let x = args[0];
        let ctx = self.ctx;
        let order = match args.get(1) {
            None => 0,
            Some(&n) => match ctx.view(n)? {
                NodeView::Integer(n) => n.to_i64().filter(|n| (0..=128).contains(n)),
                _ => None,
            }
            .ok_or_else(|| self.no_rule(e))?,
        };
        let probe = self.expand(x, Bound::new(0, 1))?;
        let Coefficient::Rational(point) = self.constant_part(&probe, head.name())? else {
            return Err(self.no_rule(e));
        };
        if head == Named::LogGamma && point.signum() <= 0 {
            if !point.is_zero() || !self.place.one_sided() {
                return Err(self.no_rule(e));
            }
            let approach = self.with_valuation(x, bound)?;
            if approach.valuation().is_none_or(|v| v <= 0)
                || !self.arithmetic.is_positive(&approach.coefficients[0])?
            {
                return Err(self.no_rule(e));
            }
            let shifted = ctx.add(x, ctx.integer(Integer::ONE)?)?;
            let regular = self.expand(head.call(ctx, &[shifted])?, bound)?;
            let log = self.logarithm_of(x, bound)?.negate(&self.arithmetic)?;
            self.cite("Verin.Rules.logGammaShift");
            return Series::add(&self.arithmetic, &regular, &log);
        }
        if point.is_integer() && point.signum() <= 0 {
            let shift = point
                .numerator()
                .to_i64()
                .filter(|n| (-128..=0).contains(n))
                .map(|n| 1 - n)
                .ok_or_else(|| self.no_rule(e))?;
            let int = |n| ctx.integer(Integer::from_i64(n));
            let shifted = ctx.add(x, int(shift)?)?;
            if head == Named::GammaFunction {
                self.cite("Verin.Rules.gammaShiftOffPoles");
                let mut value = head.call(ctx, &[shifted])?;
                for k in 0..shift {
                    ctx.check()?;
                    let factor = ctx.add(x, int(k)?)?;
                    value = ctx.multiply(value, ctx.power(factor, int(-1)?)?)?;
                }
                return self.expand(value, bound);
            }
            self.cite("Verin.Rules.polygammaShiftOffPoles");
            let sign = if order % 2 == 0 { -1 } else { 1 };
            let mut factor = Integer::from_i64(sign);
            for k in 2..=order {
                factor = factor.multiply(&Integer::from_i64(k), ctx.run())?;
            }
            let coefficient = ctx.integer(factor)?;
            let mut value = head.call(ctx, &[shifted, int(order)?])?;
            for k in 0..shift {
                ctx.check()?;
                let term = ctx.power(ctx.add(x, int(k)?)?, int(-1 - order)?)?;
                value = ctx.add(value, ctx.multiply(coefficient, term)?)?;
            }
            return self.expand(value, bound);
        }
        self.gamma_regular_jet(x, head, point, order, bound)
    }

    fn gamma_regular_jet(
        &mut self,
        x: Expr,
        head: Named,
        point: Rational,
        order: i64,
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let at = ctx.rational(point)?;
        let int = |n| ctx.integer(Integer::from_i64(n));
        let inner = self.expand(
            x,
            if bound.units(1) < 1 {
                Bound::new(0, 1)
            } else {
                bound
            },
        )?;
        if inner.logs != 0 || inner.coefficient_logs != 0 {
            return Err(self.no_rule(x));
        }
        let (constant, delta) = self.split_constant(inner, head.name())?;
        debug_assert_eq!(constant, self.arithmetic.read(at)?);
        let valuation = delta.valuation().unwrap_or(delta.order);
        let powers = if delta.is_zero_exactly() {
            0
        } else {
            (bound.units(delta.denominator) - 1)
                .div_euclid(valuation)
                .max(0)
        };
        let constant = match head {
            Named::GammaFunction => Coefficient::zero(),
            Named::LogGamma => self.arithmetic.read(head.call(ctx, &[at])?)?,
            Named::Polygamma => self.arithmetic.read(head.call(ctx, &[at, int(order)?])?)?,
            _ => unreachable!(),
        };
        let mut coefficients = vec![constant];
        let mut factorial = Integer::ONE;
        for k in 1..=powers {
            ctx.check()?;
            factorial = factorial.multiply(&Integer::from_i64(k), ctx.run())?;
            let n = if head == Named::Polygamma {
                order + k
            } else {
                k - 1
            };
            let value = Named::Polygamma.call(ctx, &[at, int(n)?])?;
            let scale = Rational::new(Integer::ONE, factorial.clone(), ctx.run())?;
            coefficients.push(
                self.arithmetic
                    .multiply(&self.arithmetic.read(value)?, &Coefficient::Rational(scale))?,
            );
        }
        let a = &self.arithmetic;
        let mut series = Series::constant(Coefficient::zero());
        for c in coefficients.into_iter().rev() {
            let prod = Series::multiply(a, &delta, &series)?.truncated_to(bound);
            series = Series::add(a, &prod, &Series::constant(c))?;
        }
        if !delta.is_zero_exactly() {
            // A Taylor jet of a holomorphic function has a remainder even
            // when its inner series is an exact polynomial.
            let order = (powers + 1) * valuation;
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
        match head {
            Named::GammaFunction => {
                self.cite("Verin.Rules.derivativeGammaFunction");
                self.cite("Verin.Rules.derivativePolygamma");
                let scale = self.arithmetic.read(head.call(ctx, &[at])?)?;
                self.exponential(series, bound)?
                    .scale(&self.arithmetic, &scale)
            }
            Named::LogGamma => {
                self.cite("Verin.Rules.derivativeLogGamma");
                self.cite("Verin.Rules.derivativePolygamma");
                Ok(series.truncated_to(bound))
            }
            Named::Polygamma => {
                self.cite("Verin.Rules.derivativePolygamma");
                Ok(series.truncated_to(bound))
            }
            _ => unreachable!(),
        }
    }
}
