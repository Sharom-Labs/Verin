//! Origin jets of the exponential, trigonometric and Fresnel integrals.

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use crate::derivative::named::Named;
use verin_kernel::{BuiltinFunction as B, Error, Expr, Integer, Rational};

impl Expander<'_, '_> {
    pub(super) fn integral_origin_series(
        &mut self,
        e: Expr,
        head: Named,
        argument: Expr,
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let int = |n| ctx.integer(Integer::from_i64(n));
        let probe = self.expand(argument, Bound::new(0, 1))?;
        let center = self.constant_part(&probe, head.name())?;
        let x = if head == Named::LogarithmicIntegral {
            if !center.is_one() {
                return Err(self.no_rule(e));
            }
            ctx.construct_builtin(B::Log, &[argument])?
        } else {
            if !center.is_zero() {
                return Err(self.no_rule(e));
            }
            argument
        };
        let probe = self.with_valuation(x, Bound::new(0, 1))?;
        let logarithmic = matches!(
            head,
            Named::ExponentialIntegral
                | Named::LogarithmicIntegral
                | Named::CosineIntegral
                | Named::HyperbolicCosineIntegral
        );
        if probe.is_zero_exactly() && !logarithmic {
            return Ok(Series::constant(Coefficient::zero()));
        }
        let v = probe
            .valuation()
            .filter(|v| *v > 0)
            .ok_or_else(|| self.no_rule(e))?;
        if probe.logs != 0 || probe.coefficient_logs != 0 {
            return Err(self.no_rule(e));
        }
        let max_degree = (bound.units(probe.denominator) - 1).div_euclid(v).max(0);
        if max_degree > 128 {
            return Err(self.no_rule(e));
        }
        let fresnel = matches!(head, Named::FresnelSine | Named::FresnelCosine);
        let (first, step, alternating) = match head {
            Named::ExponentialIntegral | Named::LogarithmicIntegral => (1, 1, false),
            Named::SineIntegral => (1, 2, true),
            Named::HyperbolicSineIntegral => (1, 2, false),
            Named::CosineIntegral => (2, 2, true),
            Named::HyperbolicCosineIntegral => (2, 2, false),
            Named::FresnelSine => (1, 2, true),
            Named::FresnelCosine => (0, 2, true),
            _ => unreachable!(),
        };
        let coord = if fresnel {
            let pi = ctx.registry().function("pi").expect("registered pi");
            let half_pi = ctx.multiply(
                ctx.construct(pi, &[])?,
                ctx.rational(Rational::from_i128_ratio(1, 2)?)?,
            )?;
            ctx.multiply(half_pi, ctx.power(x, int(2)?)?)?
        } else {
            x
        };
        let degree = |k| if fresnel { 2 * k + 1 } else { k };
        let mut k = first;
        let mut factorial = Integer::from_i64(if first == 2 { 2 } else { 1 });
        let mut sign = if head == Named::CosineIntegral { -1 } else { 1 };
        let mut coefficients = Vec::new();
        while degree(k) <= max_degree {
            ctx.check()?;
            let den = factorial.multiply(&Integer::from_i64(degree(k)), ctx.run())?;
            coefficients.push(ctx.rational(Rational::new(
                Integer::from_i64(sign),
                den,
                ctx.run(),
            )?)?);
            for j in 1..=step {
                factorial = factorial.multiply(&Integer::from_i64(k + j), ctx.run())?;
            }
            if alternating {
                sign = -sign;
            }
            k += step;
        }
        let step_power = ctx.power(coord, int(step)?)?;
        let mut polynomial = int(0)?;
        for c in coefficients.into_iter().rev() {
            polynomial = ctx.add(c, ctx.multiply(step_power, polynomial)?)?;
        }
        if first != 0 {
            polynomial = ctx.multiply(ctx.power(coord, int(first)?)?, polynomial)?;
        }
        if fresnel {
            polynomial = ctx.multiply(x, polynomial)?;
        }
        if logarithmic {
            if !self.place.one_sided() {
                return Err(self.no_rule(e));
            }
            let log = |w| ctx.construct_builtin(B::Log, &[w]);
            let lead = &probe.coefficients[0];
            let logarithm = if self.arithmetic.is_positive(lead)? {
                log(x)?
            } else if crate::limit::outcome::is_real(ctx, argument)?
                && self
                    .arithmetic
                    .is_positive(&self.arithmetic.negate(lead)?)?
            {
                // The real Ei and li take the principal value. Ci and
                // Chi take the upper boundary and retain Log(-1) = iπ.
                let absolute = log(ctx.multiply(int(-1)?, x)?)?;
                if matches!(
                    head,
                    Named::CosineIntegral | Named::HyperbolicCosineIntegral
                ) {
                    ctx.add(absolute, log(int(-1)?)?)?
                } else {
                    absolute
                }
            } else {
                return Err(self.no_rule(e));
            };
            let gamma = ctx.multiply(int(-1)?, Named::Polygamma.call(ctx, &[int(1)?, int(0)?])?)?;
            polynomial = ctx.add(ctx.add(gamma, logarithm)?, polynomial)?;
        }
        let finite = self.expand(polynomial, bound)?;
        let tail = degree(k).checked_mul(v).ok_or_else(|| self.no_rule(e))?;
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

    pub(super) fn generalized_exponential_integral_series(
        &mut self,
        e: Expr,
        x: Expr,
        order: Expr,
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let n = match ctx.view(order)? {
            verin_kernel::NodeView::Integer(n) => n,
            verin_kernel::NodeView::Rational(q) => {
                return self.nonintegral_exponential_integral_series(e, x, q.clone(), bound);
            }
            _ => return Err(self.no_rule(e)),
        };
        let n = n
            .to_i64()
            .filter(|n| (-127..=128).contains(n))
            .ok_or_else(|| self.no_rule(e))?;
        let int = |i| ctx.integer(Integer::from_i64(i));
        if n <= 0 {
            let upper = Named::GammaUpper.call(ctx, &[x, int(1 - n)?])?;
            return self.expand(ctx.multiply(ctx.power(x, int(n - 1)?)?, upper)?, bound);
        }
        let probe = self.with_valuation(x, Bound::new(0, 1))?;
        if !self.place.one_sided()
            || probe.valuation().is_none_or(|v| v <= 0)
            || !self.arithmetic.is_positive(&probe.coefficients[0])?
            || !crate::limit::outcome::is_real(ctx, x)?
        {
            return Err(self.no_rule(e));
        }
        let nx = ctx.multiply(int(-1)?, x)?;
        let exponential = ctx.construct_builtin(B::Exp, &[nx])?;
        let mut value = ctx.multiply(int(-1)?, Named::ExponentialIntegral.call(ctx, &[nx])?)?;
        for k in 1..n {
            ctx.check()?;
            let numerator = ctx.add(exponential, ctx.multiply(nx, value)?)?;
            value = ctx.multiply(
                ctx.rational(Rational::from_i128_ratio(1, i128::from(k))?)?,
                numerator,
            )?;
        }
        self.expand(value, bound)
    }

    /// Off integral orders, the singular term Γ(1−s)x^(s−1) is
    /// accompanied by the entire series -Σ (-x)^k/(k!(k+1−s)).
    fn nonintegral_exponential_integral_series(
        &mut self,
        e: Expr,
        x: Expr,
        order: Rational,
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let probe = self.with_valuation(x, Bound::new(0, 1))?;
        let v = probe
            .valuation()
            .filter(|v| *v > 0)
            .ok_or_else(|| self.no_rule(e))?;
        if !self.place.one_sided()
            || probe.logs != 0
            || probe.coefficient_logs != 0
            || !self.arithmetic.is_positive(&probe.coefficients[0])?
            || !crate::limit::outcome::is_real(ctx, x)?
        {
            return Err(self.no_rule(e));
        }
        let int = |n| ctx.integer(Integer::from_i64(n));
        let rational = |n| Rational::from_integer(Integer::from_i64(n));
        let shape = Rational::ONE.add(&order.negate(), ctx.run())?;
        let gamma = Named::GammaFunction.call(ctx, &[ctx.rational(shape.clone())?])?;
        let power = ctx.power(x, ctx.rational(shape.negate())?)?;
        let singular = self.expand(ctx.multiply(gamma, power)?, bound)?;
        let count = (bound.units(probe.denominator) - 1).div_euclid(v) + 1;
        if count > 128 {
            return Err(self.no_rule(e));
        }
        let mut coefficients = Vec::with_capacity(count.max(0) as usize);
        let mut term = rational(-1);
        for k in 0..count {
            ctx.check()?;
            let divisor = shape.add(&rational(k), ctx.run())?;
            coefficients.push(ctx.rational(term.divide(&divisor, ctx.run())?)?);
            term = term.divide(&rational(-1 - k), ctx.run())?;
        }
        let mut polynomial = int(0)?;
        for c in coefficients.into_iter().rev() {
            polynomial = ctx.add(c, ctx.multiply(x, polynomial)?)?;
        }
        let analytic = self.expand(polynomial, bound)?;
        let tail = count.max(0).checked_mul(v).ok_or_else(|| self.no_rule(e))?;
        let remainder = Series {
            denominator: probe.denominator,
            start: tail,
            order: tail,
            coefficients: Vec::new(),
            logs: 0,
            coefficient_logs: 0,
        };
        let regular = Series::add(&self.arithmetic, &analytic, &remainder)?;
        Ok(Series::add(&self.arithmetic, &singular, &regular)?.truncated_to(bound))
    }
}
