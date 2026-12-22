//! Maclaurin series of the two Airy solutions, using y'' = x y.

use verin_kernel::{Error, Expr, Integer, Rational};

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use crate::derivative::named::Named;

impl Expander<'_, '_> {
    pub(super) fn airy_series(
        &mut self,
        e: Expr,
        head: Named,
        x: Expr,
        bound: Bound,
    ) -> Result<Series, Error> {
        let inner = self.expand(
            x,
            if bound.numerator < 0 {
                Bound::new(0, 1)
            } else {
                bound
            },
        )?;
        if inner.logs != 0 || inner.coefficient_logs != 0 {
            return Err(self.no_rule(e));
        }
        if !self.constant_part(&inner, head.name())?.is_zero() {
            return Err(self.no_rule(e));
        }
        let ctx = self.ctx;
        let valuation = inner.valuation().unwrap_or(inner.order);
        let count = if inner.is_zero_exactly() {
            0
        } else {
            (bound.units(inner.denominator) - 1)
                .div_euclid(valuation)
                .max(0)
        };
        let a = &self.arithmetic;
        let scale = |numerator, denominator| -> Result<Expr, Error> {
            let n = ctx.rational(Rational::from_i128_ratio(numerator, denominator)?)?;
            let three = ctx.integer(Integer::from_i64(3))?;
            let gamma = Named::GammaFunction.call(ctx, &[n])?;
            let prefactor = ctx.multiply(ctx.power(three, n)?, gamma)?;
            ctx.power(prefactor, ctx.integer(Integer::from_i64(-1))?)
        };
        let start = scale(2, 3)?;
        let slope = scale(1, 3)?;
        let (start, slope) = if head == Named::AiryAi {
            (
                start,
                ctx.multiply(ctx.integer(Integer::from_i64(-1))?, slope)?,
            )
        } else {
            let three = ctx.integer(Integer::from_i64(3))?;
            let sqrt_three = ctx.power(three, ctx.rational(Rational::from_i128_ratio(1, 2)?)?)?;
            (
                ctx.multiply(sqrt_three, start)?,
                ctx.multiply(sqrt_three, slope)?,
            )
        };
        let mut coefficients = vec![a.read(start)?, a.read(slope)?, Coefficient::zero()];
        for n in 3..=count {
            ctx.check()?;
            let multiplier = Rational::from_i128_ratio(1, i128::from(n) * i128::from(n - 1))?;
            coefficients.push(a.multiply(
                &coefficients[(n - 3) as usize],
                &Coefficient::Rational(multiplier),
            )?);
        }
        let mut series = Series::constant(Coefficient::zero());
        for coefficient in coefficients.into_iter().take(count as usize + 1).rev() {
            let product = Series::multiply(a, &inner, &series)?.truncated_to(bound);
            series = Series::add(a, &product, &Series::constant(coefficient))?;
        }
        if !inner.is_zero_exactly() {
            let order = (count + 1) * valuation;
            series = Series::add(
                a,
                &series,
                &Series {
                    denominator: inner.denominator,
                    start: order,
                    order,
                    coefficients: Vec::new(),
                    logs: 0,
                    coefficient_logs: 0,
                },
            )?;
        }
        self.cite(match head {
            Named::AiryAi => "Verin.Rules.airyAiDifferentialEquation",
            Named::AiryBi => "Verin.Rules.airyBiDifferentialEquation",
            _ => unreachable!(),
        });
        Ok(series.truncated_to(bound))
    }
}
