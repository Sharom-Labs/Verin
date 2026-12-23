//! Lagrange inversion for the ordinary and square-root inverse germs of w exp(w).

use verin_kernel::{Error, Expr, Integer, NodeView, Rational};

mod regular;

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};

impl Expander<'_, '_> {
    pub(super) fn lambert_series(
        &mut self,
        e: Expr,
        z: Expr,
        branch: Expr,
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let NodeView::Integer(branch) = ctx.view(branch)? else {
            return Err(self.no_rule(e));
        };
        let Some(branch @ (-1 | 0)) = branch.to_i64() else {
            return Err(self.no_rule(e));
        };
        let int = |n| ctx.integer(Integer::from_i64(n));
        let rat = |p, q| Rational::from_i128_ratio(p, q);
        let zero = Rational::from_integer(Integer::ZERO);
        let initial = self.expand(z, Bound::new(0, 1))?;
        let center = self.constant_part(&initial, "lambert_w")?;
        let critical = !center.is_zero();
        let (coordinate, probe) = if critical {
            let euler = ctx
                .registry()
                .function("E")
                .expect("registered Euler constant");
            let euler = ctx.construct(euler, &[])?;
            let inv_e = ctx.power(euler, int(-1)?)?;
            // Cancel the branch point in the series ring before scaling.
            // Multiplying first would ask a structural simplifier to prove
            // that E*exp(-1) is exactly one.
            let offset = ctx.add(z, inv_e)?;
            let a = &self.arithmetic;
            // e < 3 certifies a branch-interior neighborhood for rational
            // centers at or above −1/3, even when mixed-sign facts are unknown.
            let rational_interior = match &center {
                Coefficient::Rational(q) => q.add(&rat(1, 3)?, ctx.run())?.signum() >= 0,
                _ => false,
            };
            let real_interior = rational_interior
                || (a.is_real(&center)?
                    && (a.is_positive(&center)?
                        || a.is_positive(&a.add(&center, &a.read(inv_e)?)?)?));
            if real_interior && (branch == 0 || a.is_positive(&a.negate(&center)?)?) {
                return self.lambert_regular(e, z, &center, branch, bound);
            }
            let d = self.with_valuation(offset, Bound::new(0, 1))?;
            if !self.place.one_sided()
                || d.valuation().is_none_or(|k| k <= 0)
                || !self.arithmetic.is_positive(&d.coefficients[0])?
            {
                return Err(self.no_rule(e));
            }
            let p = ctx.power(
                ctx.multiply(ctx.multiply(int(2)?, euler)?, offset)?,
                ctx.rational(rat(1, 2)?)?,
            )?;
            let p = if branch == -1 {
                ctx.multiply(int(-1)?, p)?
            } else {
                p
            };
            (p, self.with_valuation(p, Bound::new(0, 1))?)
        } else {
            if branch != 0 {
                return Err(self.no_rule(e));
            }
            (z, self.with_valuation(z, Bound::new(0, 1))?)
        };
        if probe.is_zero_exactly() {
            return Ok(Series::constant(Coefficient::integer(if critical {
                -1
            } else {
                0
            })));
        }
        let v = probe
            .valuation()
            .filter(|v| *v > 0)
            .ok_or_else(|| self.no_rule(e))?;
        if probe.logs != 0 || probe.coefficient_logs != 0 {
            return Err(self.no_rule(e));
        }
        let count = (bound.units(probe.denominator) - 1).div_euclid(v).max(0);
        if count > 48 {
            return Err(self.no_rule(e));
        }
        let mut coefficients = vec![if critical { rat(-1, 1)? } else { zero.clone() }];
        if critical {
            // 2(1 + ex) = u² A(u), u = w+1, A = 1 + 2u/3 + ... .
            // [p^k]u(p) = [u^(k-1)] A(u)^(-k/2) / k by Lagrange inversion.
            let mut base = vec![Rational::ONE];
            for i in 1..count {
                let r = rat(i128::from(i + 1), i128::from(i * (i + 2)))?;
                base.push(base[(i - 1) as usize].multiply(&r, ctx.run())?);
            }
            for k in 1..=count {
                let mut power = vec![Rational::ONE];
                for j in 1..k {
                    let mut b = zero.clone();
                    for i in 1..=j {
                        ctx.check()?;
                        let r = rat(i128::from((2 - k) * i - 2 * j), i128::from(2 * j))?;
                        let product =
                            base[i as usize].multiply(&power[(j - i) as usize], ctx.run())?;
                        b = b.add(&product.multiply(&r, ctx.run())?, ctx.run())?;
                    }
                    power.push(b);
                }
                coefficients.push(
                    power
                        .last()
                        .expect("constant term one")
                        .multiply(&rat(1, i128::from(k))?, ctx.run())?,
                );
            }
        } else {
            let mut factorial = Integer::ONE;
            for k in 1..=count {
                ctx.check()?;
                factorial = factorial.multiply(&Integer::from_i64(k), ctx.run())?;
                let scale = Rational::new(Integer::ONE, factorial.clone(), ctx.run())?;
                coefficients.push(
                    rat(i128::from(-k), 1)?
                        .power(k - 1, ctx.run())?
                        .multiply(&scale, ctx.run())?,
                );
            }
        }
        let mut polynomial = int(0)?;
        for c in coefficients.into_iter().rev() {
            polynomial = ctx.add(ctx.rational(c)?, ctx.multiply(coordinate, polynomial)?)?;
        }
        let finite = self.expand(polynomial, bound)?;
        let tail = (count + 1).checked_mul(v).ok_or_else(|| self.no_rule(e))?;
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

    /// At z=0 the defining disk series is locally uniform in bounded s
    /// and shifts in the right half-plane. Approximate a near a certified
    /// positive real center and leave the principal powers intact.
    pub(super) fn lerch_series(
        &mut self,
        e: Expr,
        args: &[Expr],
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let [z, s, a] = [args[0], args[1], args[2]];
        let origin = Bound::new(0, 1);
        let zp = self.with_valuation(z, origin)?;
        let sp = self.expand(s, origin)?;
        let ap = self.expand(a, origin)?;
        if [&zp, &sp, &ap]
            .iter()
            .any(|p| p.logs != 0 || p.coefficient_logs != 0)
            || sp.valuation().is_some_and(|v| v < 0)
        {
            return Err(self.no_rule(e));
        }
        let center = self.constant_part(&ap, "lerch_transcendent")?;
        if !self.arithmetic.is_positive(&center)? {
            return Err(self.no_rule(e));
        }
        let int = |n| ctx.integer(Integer::from_i64(n));
        let exponent = ctx.multiply(int(-1)?, s)?;
        if zp.is_zero_exactly() {
            return self.expand(ctx.power(a, exponent)?, bound);
        }
        let v = zp
            .valuation()
            .filter(|v| *v > 0)
            .ok_or_else(|| self.no_rule(e))?;
        let count = (bound.units(zp.denominator) - 1).div_euclid(v).max(0);
        if count > 128 {
            return Err(self.no_rule(e));
        }
        let mut polynomial = int(0)?;
        for k in (0..=count).rev() {
            ctx.check()?;
            let coefficient = ctx.power(ctx.add(a, int(k)?)?, exponent)?;
            polynomial = ctx.add(coefficient, ctx.multiply(z, polynomial)?)?;
        }
        let finite = self.expand(polynomial, bound)?;
        let tail = (count + 1).checked_mul(v).ok_or_else(|| self.no_rule(e))?;
        let remainder = Series {
            denominator: zp.denominator,
            start: tail,
            order: tail,
            coefficients: Vec::new(),
            logs: 0,
            coefficient_logs: 0,
        };
        Ok(Series::add(&self.arithmetic, &finite, &remainder)?.truncated_to(bound))
    }
}
