//! Positive-side origin germs of Y and K. Noninteger rational orders use
//! two Puiseux series. The integer limit separates into a finite polar
//! part, a logarithm times the first-kind series, and a harmonic-weighted
//! regular part.

use verin_kernel::{BuiltinFunction as B, Error, Expr, Integer, Rational};

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use crate::derivative::named::Named;

impl Expander<'_, '_> {
    pub(super) fn bessel_second_series(
        &mut self,
        e: Expr,
        head: Named,
        x: Expr,
        nu: Expr,
        bound: Bound,
    ) -> Result<Series, Error> {
        let Coefficient::Rational(order) = self.arithmetic.read(nu)? else {
            return Err(self.no_rule(e));
        };
        if order.is_integer() {
            let n = order
                .numerator()
                .to_i64()
                .filter(|n| n.unsigned_abs() <= 32)
                .ok_or_else(|| self.no_rule(e))?;
            return self.bessel_integer_log_series(e, head, x, n, bound);
        }
        let ctx = self.ctx;
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let pi = ctx.registry().function("pi").expect("registered pi");
        let pi = ctx.construct(pi, &[])?;
        let angle = ctx.multiply(pi, nu)?;
        let sine = ctx.construct_builtin(B::Sin, &[angle])?;
        let reciprocal = ctx.power(sine, minus)?;
        let (first_kind, at_order, at_reflected_order) = if head == Named::BesselY {
            let cosine = ctx.construct_builtin(B::Cos, &[angle])?;
            (
                Named::BesselJ,
                ctx.multiply(cosine, reciprocal)?,
                ctx.multiply(minus, reciprocal)?,
            )
        } else {
            let half = ctx.rational(Rational::from_i128_ratio(1, 2)?)?;
            let scale = ctx.multiply(ctx.multiply(half, pi)?, reciprocal)?;
            (Named::BesselI, ctx.multiply(minus, scale)?, scale)
        };
        // Each first-kind stream uses the same positive approach and
        // knows its own first omitted Puiseux power. Combine both tails.
        let at_order_series = self.bessel_first_series(e, first_kind, x, nu, bound)?;
        let reflected = ctx.rational(order.negate())?;
        let at_reflected_series = self.bessel_first_series(e, first_kind, x, reflected, bound)?;
        let a = &self.arithmetic;
        Series::add(
            a,
            &at_order_series.scale(a, &a.read(at_order)?)?,
            &at_reflected_series.scale(a, &a.read(at_reflected_order)?)?,
        )
    }

    fn bessel_integer_log_series(
        &mut self,
        e: Expr,
        head: Named,
        x: Expr,
        order: i64,
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let n = order.abs();
        let half = |p| Rational::from_i128_ratio(p, 2);
        let q = |p, d| Rational::from_i128_ratio(p, d);
        let exact = |q| ctx.rational(q);
        let int = |n| ctx.integer(Integer::from_i64(n));
        let minus = int(-1)?;
        let modified = head == Named::BesselK;
        let probe = self.with_valuation(x, Bound::new(0, 1))?;
        let v = probe
            .valuation()
            .filter(|v| *v > 0)
            .ok_or_else(|| self.no_rule(e))?;
        if !self.place.one_sided()
            || probe.logs != 0
            || probe.coefficient_logs != 0
            || !self.arithmetic.is_positive(&probe.coefficients[0])?
        {
            return Err(self.no_rule(e));
        }
        let maximum_power = (bound.units(probe.denominator) - 1).div_euclid(v);
        let count = ((maximum_power - n).div_euclid(2) + 1).max(0);
        if count > 96 {
            return Err(self.no_rule(e));
        }
        let pi = ctx.registry().function("pi").expect("registered pi");
        let inverse_pi = ctx.power(ctx.construct(pi, &[])?, minus)?;
        let h = ctx.multiply(exact(half(1)?)?, x)?;
        let h2 = ctx.power(h, int(2)?)?;
        let factorial = |n| -> Result<Integer, Error> {
            let mut f = Integer::ONE;
            for k in 2..=n {
                f = f.multiply(&Integer::from_i64(k), ctx.run())?;
            }
            Ok(f)
        };
        let mut polar = int(0)?;
        if n > 0 {
            let mut ratio = Rational::from_integer(factorial(n - 1)?);
            let mut coeffs = vec![ratio.clone()];
            for k in 1..n {
                ratio = ratio.multiply(
                    &q(if modified { -1 } else { 1 }, i128::from(k * (n - k)))?,
                    ctx.run(),
                )?;
                coeffs.push(ratio.clone());
            }
            for c in coeffs.into_iter().rev() {
                polar = ctx.add(exact(c)?, ctx.multiply(h2, polar)?)?;
            }
            polar = ctx.multiply(ctx.power(h, int(-n)?)?, polar)?;
            polar = ctx.multiply(
                if modified {
                    exact(half(1)?)?
                } else {
                    ctx.multiply(minus, inverse_pi)?
                },
                polar,
            )?;
        }
        let mut result = polar;
        if count > 0 {
            let psi = Named::Polygamma.call(ctx, &[int(1)?, int(0)?])?;
            let ln = ctx.construct_builtin(B::Log, &[h])?;
            let ln_minus_psi = ctx.add(ln, ctx.multiply(minus, psi)?)?;
            let mut harmonics = Rational::from_integer(Integer::ZERO);
            for k in 1..=n {
                harmonics = harmonics.add(&q(1, i128::from(k))?, ctx.run())?;
            }
            let mut stream = Rational::new(Integer::ONE, factorial(n)?, ctx.run())?;
            let mut coeffs = Vec::with_capacity(count as usize);
            for k in 0..count {
                ctx.check()?;
                let c = ctx.add(
                    ctx.multiply(int(2)?, ln_minus_psi)?,
                    ctx.multiply(minus, exact(harmonics.clone())?)?,
                )?;
                coeffs.push(ctx.multiply(exact(stream.clone())?, c)?);
                let j = k + 1;
                harmonics = harmonics
                    .add(&q(1, i128::from(j))?, ctx.run())?
                    .add(&q(1, i128::from(n + j))?, ctx.run())?;
                stream = stream.multiply(
                    &q(if modified { 1 } else { -1 }, i128::from(j * (n + j)))?,
                    ctx.run(),
                )?;
            }
            let mut regular = int(0)?;
            for c in coeffs.into_iter().rev() {
                regular = ctx.add(c, ctx.multiply(h2, regular)?)?;
            }
            regular = ctx.multiply(ctx.power(h, int(n)?)?, regular)?;
            let scale = if modified {
                exact(half(if n % 2 == 0 { -1 } else { 1 })?)?
            } else {
                inverse_pi
            };
            result = ctx.add(result, ctx.multiply(scale, regular)?)?;
        }
        if !modified && order < 0 && order % 2 != 0 {
            result = ctx.multiply(minus, result)?;
        }
        let finite = self.expand(result, bound)?;
        let tail = (n + 2 * count)
            .checked_mul(v)
            .ok_or_else(|| self.no_rule(e))?;
        let remainder = Series {
            denominator: probe.denominator,
            start: tail,
            order: tail,
            coefficients: Vec::new(),
            logs: 1,
            coefficient_logs: 0,
        };
        Ok(Series::add(&self.arithmetic, &finite, &remainder)?.truncated_to(bound))
    }
}
