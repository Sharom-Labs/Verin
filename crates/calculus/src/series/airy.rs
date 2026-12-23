//! Taylor series of the two Airy solutions, using y'' = x y.

use verin_kernel::{Error, Expr, Integer, Rational};

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use crate::derivative::{airy_slope, named::Named};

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
        let (center, inner) = self.split_constant(inner, head.name())?;
        let regular_center = !center.is_zero();
        if regular_center {
            self.cite(match head {
                Named::AiryAi => "Verin.Rules.derivativeAiryAi",
                Named::AiryBi => "Verin.Rules.derivativeAiryBi",
                _ => unreachable!(),
            });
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
        let (start, slope) = if regular_center {
            let point = a.to_expr(&center)?;
            if !ctx.facts(point)?.is_finite_scalar() {
                return Err(self.no_rule(e));
            }
            (head.call(ctx, &[point])?, airy_slope(ctx, head, point)?)
        } else if head == Named::AiryAi {
            (
                scale(2, 3)?,
                ctx.multiply(ctx.integer(Integer::from_i64(-1))?, scale(1, 3)?)?,
            )
        } else {
            let three = ctx.integer(Integer::from_i64(3))?;
            let sqrt_three = ctx.power(three, ctx.rational(Rational::from_i128_ratio(1, 2)?)?)?;
            (
                ctx.multiply(sqrt_three, scale(2, 3)?)?,
                ctx.multiply(sqrt_three, scale(1, 3)?)?,
            )
        };
        let mut coefficients = vec![a.read(start)?, a.read(slope)?];
        for n in 2..=count {
            ctx.check()?;
            let multiplier = Rational::from_i128_ratio(1, i128::from(n) * i128::from(n - 1))?;
            // y'' = (center + t) y in the translated coordinate.
            let mut term = if n == 2 {
                Coefficient::zero()
            } else {
                coefficients[(n - 3) as usize].clone()
            };
            if regular_center {
                term = a.add(
                    &term,
                    &a.multiply(&center, &coefficients[(n - 2) as usize])?,
                )?;
            }
            coefficients.push(a.multiply(&term, &Coefficient::Rational(multiplier))?);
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
