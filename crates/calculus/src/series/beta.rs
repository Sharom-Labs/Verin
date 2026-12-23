//! Meromorphic complete beta and positive-shape incomplete beta endpoint jets.

use verin_kernel::{Error, Expr, Integer, Rational};

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use crate::derivative::named::Named;

impl Expander<'_, '_> {
    /// Take the gamma quotient in the local series ring, not by evaluating
    /// any pole at the center. The user-selected one-variable path matters:
    /// intersecting singular hyperplanes need not have a common limit.
    pub(super) fn complete_beta_series(
        &mut self,
        args: &[Expr],
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let [a, b] = [args[0], args[1]];
        let gamma = |x| Named::GammaFunction.call(ctx, &[x]);
        let denominator = gamma(ctx.add(a, b)?)?;
        let inverse = ctx.power(denominator, ctx.integer(Integer::from_i64(-1))?)?;
        let quotient = ctx.multiply(ctx.multiply(gamma(a)?, gamma(b)?)?, inverse)?;
        self.expand(quotient, bound)
    }

    pub(super) fn beta_endpoint_series(
        &mut self,
        e: Expr,
        head: Named,
        args: &[Expr],
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let [x, alpha, beta] = [args[0], args[1], args[2]];
        let rational = |a| match self.arithmetic.read(a)? {
            Coefficient::Rational(q) if q.signum() > 0 => Ok(q),
            _ => Err(self.no_rule(e)),
        };
        let (a, b) = (rational(alpha)?, rational(beta)?);
        let origin = Bound::new(0, 1);
        let x_probe = self.expand(x, origin)?;
        let center = self.constant_part(&x_probe, head.name())?;
        let (z, a, b, upper) = if center.is_zero() {
            (x, a, b, false)
        } else if center.is_one() {
            let one = ctx.integer(Integer::ONE)?;
            let minus = ctx.integer(Integer::from_i64(-1))?;
            (ctx.add(one, ctx.multiply(minus, x)?)?, b, a, true)
        } else {
            return Err(self.no_rule(e));
        };
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let scale = (upper || head == Named::BetaRegularized)
            .then(|| Named::Beta.call(ctx, &[alpha, beta]))
            .transpose()?;
        let total = if upper {
            if head == Named::BetaRegularized {
                Coefficient::one()
            } else {
                self.arithmetic.read(scale.expect("beta scale"))?
            }
        } else {
            Coefficient::zero()
        };
        let probe = self.with_valuation(z, origin)?;
        if probe.is_zero_exactly() {
            return Ok(Series::constant(total).truncated_to(bound));
        }
        let v = probe
            .valuation()
            .filter(|v| *v > 0)
            .ok_or_else(|| self.no_rule(e))?;
        if probe.logs != 0
            || probe.coefficient_logs != 0
            || ((!a.is_integer())
                && (!self.place.one_sided()
                    || !self.arithmetic.is_positive(&probe.coefficients[0])?))
        {
            return Err(self.no_rule(e));
        }
        let (Some(p), Some(q)) = (a.numerator().to_i64(), a.denominator().to_i64()) else {
            return Err(self.no_rule(e));
        };
        if q > 1024 {
            return Err(self.no_rule(e));
        }
        let denominator = q
            .checked_mul(probe.denominator)
            .ok_or_else(|| self.no_rule(e))?;
        let l = i128::from(v) * i128::from(p);
        let step = i128::from(v) * i128::from(q);
        let d = i128::from(bound.denominator);
        let count = ((i128::from(bound.numerator) * i128::from(denominator) - d * l)
            .div_euclid(d * step)
            + 1)
        .max(0);
        if count > 128 {
            return Err(self.no_rule(e));
        }
        let tail = i64::try_from(l + step * count).map_err(|_| self.no_rule(e))?;
        let mut coefficients = Vec::with_capacity(count as usize);
        let mut binomial = Rational::ONE;
        for k in 0..count {
            ctx.check()?;
            let a_k = Rational::from_i128_ratio(i128::from(p) + i128::from(q) * k, i128::from(q))?;
            coefficients.push(ctx.rational(binomial.divide(&a_k, ctx.run())?)?);
            let j = Rational::from_i128_ratio(k + 1, 1)?;
            binomial = binomial.multiply(
                &j.add(&b.negate(), ctx.run())?.divide(&j, ctx.run())?,
                ctx.run(),
            )?;
        }
        let mut poly = ctx.integer(Integer::ZERO)?;
        for c in coefficients.into_iter().rev() {
            poly = ctx.add(c, ctx.multiply(z, poly)?)?;
        }
        let remainder = Series {
            denominator,
            start: tail,
            order: tail,
            coefficients: Vec::new(),
            logs: 0,
            coefficient_logs: 0,
        };
        let finite = if count == 0 {
            remainder
        } else {
            let primitive = ctx.multiply(ctx.power(z, ctx.rational(a)?)?, poly)?;
            let term = if head == Named::BetaRegularized {
                ctx.multiply(primitive, ctx.power(scale.expect("beta scale"), minus)?)?
            } else {
                primitive
            };
            let expansion = self.expand(term, bound)?;
            Series::add(&self.arithmetic, &expansion, &remainder)?
        };
        let result = if upper {
            Series::add(
                &self.arithmetic,
                &Series::constant(total),
                &finite.negate(&self.arithmetic)?,
            )?
        } else {
            finite
        };
        Ok(result.truncated_to(bound))
    }
}
