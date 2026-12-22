//! Origin germs for the first-kind cylindrical Bessel family. For
//! nonintegral orders the principal-power factor is kept intact.

use verin_kernel::{Error, Expr, Integer, Rational};

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use crate::derivative::named::Named;

impl Expander<'_, '_> {
    pub(super) fn bessel_first_series(
        &mut self,
        e: Expr,
        head: Named,
        x: Expr,
        order: Expr,
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let Coefficient::Rational(nu) = self.arithmetic.read(order)? else {
            return Err(self.no_rule(e));
        };
        let (Some(mut p), Some(q)) = (nu.numerator().to_i64(), nu.denominator().to_i64()) else {
            return Err(self.no_rule(e));
        };
        if q > 1024 || p.unsigned_abs() > 1024 {
            return Err(self.no_rule(e));
        }
        let leading = self.with_valuation(x, Bound::new(0, 1))?;
        let v = leading
            .valuation()
            .filter(|&v| v > 0)
            .ok_or_else(|| self.no_rule(e))?;
        if leading.logs != 0
            || leading.coefficient_logs != 0
            || (q > 1
                && (!self.place.one_sided()
                    || !self.arithmetic.is_positive(&leading.coefficients[0])?))
        {
            return Err(self.no_rule(e));
        }
        let reflected_sign = if q == 1 && p < 0 {
            p = -p;
            if head == Named::BesselJ && p % 2 != 0 {
                -1
            } else {
                1
            }
        } else {
            1
        };
        let den = leading
            .denominator
            .checked_mul(q)
            .ok_or_else(|| self.no_rule(e))?;
        let d = i128::from(bound.denominator);
        let start = i128::from(v) * i128::from(p);
        let step = 2 * i128::from(v) * i128::from(q);
        let count =
            ((i128::from(bound.numerator) * i128::from(den) - start * d).div_euclid(step * d) + 1)
                .max(0);
        if count > 256 {
            return Err(self.no_rule(e));
        }
        let tail = i64::try_from(start + step * count).map_err(|_| self.no_rule(e))?;
        let remainder = Series {
            denominator: den,
            start: tail,
            order: tail,
            coefficients: Vec::new(),
            logs: 0,
            coefficient_logs: 0,
        };
        if count == 0 {
            return Ok(remainder);
        }
        let ratio = |num, den| ctx.rational(Rational::from_i128_ratio(num, den)?);
        let int = |n| ctx.integer(Integer::from_i64(n));
        let half_x = ctx.multiply(x, ratio(1, 2)?)?;
        let x_squared = ctx.power(half_x, int(2)?)?;
        let gamma = Named::GammaFunction.call(ctx, &[ratio(i128::from(p + q), i128::from(q))?])?;
        let prefactor = ctx.multiply(
            ctx.power(half_x, ratio(i128::from(p), i128::from(q))?)?,
            ctx.power(gamma, int(-1)?)?,
        )?;
        let mut coefficient = Rational::from_integer(Integer::from_i64(reflected_sign));
        let mut coefficients = Vec::with_capacity(count as usize);
        coefficients.push(ctx.rational(coefficient.clone())?);
        let sign = if head == Named::BesselJ { -1 } else { 1 };
        for n in 1..count {
            ctx.check()?;
            let factor = Rational::from_i128_ratio(
                sign * i128::from(q),
                n * (i128::from(p) + n * i128::from(q)),
            )?;
            coefficient = coefficient.multiply(&factor, ctx.run())?;
            coefficients.push(ctx.rational(coefficient.clone())?);
        }
        let mut polynomial = int(0)?;
        for coefficient in coefficients.into_iter().rev() {
            polynomial = ctx.add(coefficient, ctx.multiply(x_squared, polynomial)?)?;
        }
        let finite = self.expand(ctx.multiply(prefactor, polynomial)?, bound)?;
        self.cite(match head {
            Named::BesselJ => "Verin.Rules.derivativeBesselFirstKind",
            Named::BesselI => "Verin.Rules.derivativeModifiedBesselFirstKind",
            _ => unreachable!(),
        });
        Ok(Series::add(&self.arithmetic, &finite, &remainder)?.truncated_to(bound))
    }
}
