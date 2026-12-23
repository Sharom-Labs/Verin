//! Origin germs of Hankel and spherical Bessel functions. Integer spherical
//! degrees have no argument cut, so use integer-power Frobenius streams.

use verin_kernel::{Error, Expr, Integer, Rational};

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use crate::derivative::named::Named;

impl Expander<'_, '_> {
    pub(super) fn bessel_composed_origin(
        &mut self,
        e: Expr,
        head: Named,
        x: Expr,
        nu: Expr,
        bound: Bound,
    ) -> Result<Series, Error> {
        let Coefficient::Rational(degree) = self.arithmetic.read(nu)? else {
            return Err(self.no_rule(e));
        };
        if matches!(head, Named::HankelFirst | Named::HankelSecond) {
            let ctx = self.ctx;
            let j = self.bessel_first_series(e, Named::BesselJ, x, nu, bound)?;
            let y = self.bessel_second_series(e, Named::BesselY, x, nu, bound)?;
            let i = ctx
                .registry()
                .function("I")
                .expect("registered imaginary unit");
            let factor = self.arithmetic.read(ctx.construct(i, &[])?)?;
            let factor = if head == Named::HankelSecond {
                self.arithmetic.negate(&factor)?
            } else {
                factor
            };
            let y = y.scale(&self.arithmetic, &factor)?;
            return Series::add(&self.arithmetic, &j, &y);
        }
        if degree.is_integer()
            && let Some(n @ 0..=64) = degree.numerator().to_i64()
        {
            return self.spherical_integer_origin(e, head, x, n, bound);
        }
        let leading = self.with_valuation(x, Bound::new(0, 1))?;
        if leading.valuation().is_none_or(|v| v <= 0)
            || leading.logs != 0
            || leading.coefficient_logs != 0
            || !self.place.one_sided()
            || !self.arithmetic.is_positive(&leading.coefficients[0])?
        {
            return Err(self.no_rule(e));
        }
        let ctx = self.ctx;
        let half = ctx.rational(Rational::from_i128_ratio(1, 2)?)?;
        let minus_half = ctx.rational(Rational::from_i128_ratio(-1, 2)?)?;
        let pi = ctx.registry().function("pi").expect("registered pi");
        let constant = ctx.power(ctx.multiply(ctx.construct(pi, &[])?, half)?, half)?;
        let cylinder = if head == Named::SphericalJ {
            Named::BesselJ
        } else {
            Named::BesselY
        };
        let value = cylinder.call(ctx, &[x, ctx.add(nu, half)?])?;
        let normalized = ctx.multiply(ctx.multiply(constant, ctx.power(x, minus_half)?)?, value)?;
        self.expand(normalized, bound)
    }

    fn spherical_integer_origin(
        &mut self,
        e: Expr,
        head: Named,
        x: Expr,
        n: i64,
        bound: Bound,
    ) -> Result<Series, Error> {
        let first = head == Named::SphericalJ;
        let leading = self.with_valuation(x, Bound::new(0, 1))?;
        let v = leading
            .valuation()
            .filter(|&v| v > 0)
            .ok_or_else(|| self.no_rule(e))?;
        if leading.logs != 0 || leading.coefficient_logs != 0 {
            return Err(self.no_rule(e));
        }
        let exponent = if first { n } else { -n - 1 };
        let max_power = (bound.units(leading.denominator) - 1).div_euclid(v);
        let count = ((max_power - exponent).div_euclid(2) + 1).max(0);
        if count > 128 {
            return Err(self.no_rule(e));
        }
        let tail = (exponent + 2 * count)
            .checked_mul(v)
            .ok_or_else(|| self.no_rule(e))?;
        let remainder = Series {
            denominator: leading.denominator,
            start: tail,
            order: tail,
            coefficients: Vec::new(),
            logs: 0,
            coefficient_logs: 0,
        };
        if count == 0 {
            return Ok(remainder);
        }
        let ctx = self.ctx;
        let int = |n| ctx.integer(Integer::from_i64(n));
        let mut product = Integer::ONE;
        // j_n starts with 1/(2n+1)!!, y_n with -(2n-1)!!.
        for k in 1..=(n - i64::from(!first)) {
            ctx.check()?;
            product = product.multiply(&Integer::from_i64(2 * k + 1), ctx.run())?;
        }
        let mut coefficient = if first {
            Rational::new(Integer::ONE, product, ctx.run())?
        } else {
            Rational::from_integer(product.negate())
        };
        let mut coefficients = vec![ctx.rational(coefficient.clone())?];
        for k in 1..count {
            ctx.check()?;
            // The spherical ODE gives this ratio, with r=n or r=-n-1.
            // The two indicial roots differ by an odd integer, so stepping
            // in even powers never divides by the other root.
            let ratio =
                Rational::from_i128_ratio(-1, i128::from(2 * k * (2 * k + 2 * exponent + 1)))?;
            coefficient = coefficient.multiply(&ratio, ctx.run())?;
            coefficients.push(ctx.rational(coefficient.clone())?);
        }
        let square = ctx.power(x, int(2)?)?;
        let mut polynomial = int(0)?;
        for c in coefficients.into_iter().rev() {
            polynomial = ctx.add(c, ctx.multiply(square, polynomial)?)?;
        }
        let value = self.expand(
            ctx.multiply(ctx.power(x, int(exponent)?)?, polynomial)?,
            bound,
        )?;
        Ok(Series::add(&self.arithmetic, &value, &remainder)?.truncated_to(bound))
    }
}
