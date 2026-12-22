//! Elliptic Taylor jets from the binomial coefficients and sine moments.

use verin_kernel::{BuiltinFunction as B, Error, Expr, Integer, Rational};

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use crate::derivative::named::Named;

impl Expander<'_, '_> {
    pub(super) fn elliptic_origin_series(
        &mut self,
        e: Expr,
        head: Named,
        args: &[Expr],
        bound: Bound,
    ) -> Result<Series, Error> {
        let (phi, n, m) = match (head, args) {
            (Named::EllipticThird, &[phi, n, m]) => (Some(phi), Some(n), m),
            (Named::EllipticThird, _) => return Err(self.no_rule(e)),
            (_, &[phi, m]) => (Some(phi), None, m),
            (_, &[m]) => (None, None, m),
            _ => return Err(self.no_rule(e)),
        };
        let ctx = self.ctx;
        let second = head == Named::EllipticSecond;
        let int = |n| ctx.integer(Integer::from_i64(n));
        let rat = |p, d| -> Result<Coefficient, Error> {
            Ok(Coefficient::Rational(Rational::from_i128_ratio(p, d)?))
        };
        let variable = match phi {
            Some(phi) => {
                // The local change of coordinate uses the inverse of sin
                // based at zero, not at another zero such as π.
                let amplitude = self.expand(phi, Bound::new(0, 1))?;
                if amplitude.logs != 0
                    || amplitude.coefficient_logs != 0
                    || !self.constant_part(&amplitude, head.name())?.is_zero()
                {
                    return Err(self.no_rule(e));
                }
                ctx.construct_builtin(B::Sin, &[phi])?
            }
            None => m,
        };
        let initial = self.expand(
            variable,
            if bound.numerator < 0 {
                Bound::new(0, 1)
            } else {
                bound
            },
        )?;
        if initial.logs != 0 || initial.coefficient_logs != 0 {
            return Err(self.no_rule(e));
        }
        let center = self.constant_part(&initial, head.name())?;
        if phi.is_none() && center.is_one() {
            return self.elliptic_complete_at_one(e, head, m, bound);
        }
        if !center.is_zero() {
            return Err(self.no_rule(e));
        }
        let v = initial.valuation().unwrap_or(initial.order);
        let last = if initial.is_zero_exactly() {
            0
        } else {
            (bound.units(initial.denominator) - 1).div_euclid(v)
        };
        if phi.is_some() {
            for p in std::iter::once(m).chain(n) {
                let probe = self.expand(p, Bound::new(0, 1))?;
                if probe.logs != 0 || probe.coefficient_logs != 0 {
                    return Err(self.no_rule(e));
                }
                self.constant_part(&probe, head.name())?;
            }
        }
        let a = &self.arithmetic;
        let (prefactor, step, mut coeffs, tail) = if phi.is_some() {
            let count = ((last - 1).div_euclid(2) + 1).clamp(0, 33);
            if count == 33 {
                return Err(self.no_rule(e));
            }
            // Products of (1-m w²)^±1/2, (1-w²)^-1/2 and
            // optionally (1-n w²)^-1. The moment of w^(2k) is
            // w^(2k+1)/(2k+1); no integration rule is registered.
            let m = self.arithmetic.read(m)?;
            let n = n.map(|n| self.arithmetic.read(n)).transpose()?;
            let mut binomial_m = vec![Coefficient::one()];
            let mut binomial_one = vec![Coefficient::one()];
            let mut pair = Vec::with_capacity(count as usize);
            let mut coeffs = Vec::with_capacity(count as usize);
            let mut powers = vec![Coefficient::one()];
            for k in 0..count {
                ctx.check()?;
                if k > 0 {
                    let (j, d) = (
                        usize::try_from(k - 1).expect("positive term"),
                        i128::from(2 * k),
                    );
                    binomial_one
                        .push(a.multiply(&binomial_one[j], &rat(i128::from(2 * k - 1), d)?)?);
                    let p = 2 * k - if second { 3 } else { 1 };
                    binomial_m.push(
                        a.multiply(&a.multiply(&binomial_m[j], &m)?, &rat(i128::from(p), d)?)?,
                    );
                    if let Some(n) = &n {
                        powers.push(a.multiply(&powers[j], n)?);
                    }
                }
                let coefficient =
                    |u: &[Coefficient], v: &[Coefficient]| -> Result<Coefficient, Error> {
                        let mut sum = Coefficient::zero();
                        for (x, y) in u.iter().zip(v.iter().rev()) {
                            sum = a.add(&sum, &a.multiply(x, y)?)?;
                        }
                        Ok(sum)
                    };
                pair.push(coefficient(&binomial_m, &binomial_one)?);
                let c = if n.is_some() {
                    coefficient(&pair, &powers)?
                } else {
                    pair[k as usize].clone()
                };
                coeffs.push(a.divide_integer(&c, 2 * k + 1)?);
            }
            (
                variable,
                ctx.power(variable, int(2)?)?,
                coeffs,
                2 * count + 1,
            )
        } else {
            if last > 96 {
                return Err(self.no_rule(e));
            }
            let pi = ctx.registry().function("pi").expect("registered pi");
            let half_pi = ctx.multiply(
                ctx.construct(pi, &[])?,
                ctx.rational(Rational::from_i128_ratio(1, 2)?)?,
            )?;
            let mut coeffs = vec![Coefficient::one()];
            let mut moment = Coefficient::one();
            for k in 1..=last {
                ctx.check()?;
                moment = a.multiply(&moment, &rat(i128::from(2 * k - 1), i128::from(2 * k))?)?;
                let mut c = a.multiply(&moment, &moment)?;
                if second {
                    c = a.divide_integer(&c, 1 - 2 * k)?;
                }
                coeffs.push(c);
            }
            (half_pi, variable, coeffs, (last + 1).max(0))
        };
        let mut polynomial = int(0)?;
        while let Some(c) = coeffs.pop() {
            polynomial = ctx.add(a.to_expr(&c)?, ctx.multiply(step, polynomial)?)?;
        }
        let mut result = self.expand(ctx.multiply(prefactor, polynomial)?, bound)?;
        if !initial.is_zero_exactly() {
            let order = v.checked_mul(tail).ok_or_else(|| self.no_rule(e))?;
            result = Series::add(
                &self.arithmetic,
                &result,
                &Series {
                    denominator: initial.denominator,
                    start: order,
                    order,
                    coefficients: Vec::new(),
                    logs: 0,
                    coefficient_logs: 0,
                },
            )?;
        }
        Ok(result.truncated_to(bound))
    }

    /// The Frobenius expansion at m=1, with u=1-m positive. The
    /// logarithmic solution for K has coefficients C_j² times
    /// log(4) - ½ log(u) - 2(H_{2j}-H_j). Obtain E from
    /// E=u K - 2u(1-u) dK/du; the u factor preserves the remainder order.
    fn elliptic_complete_at_one(
        &mut self,
        e: Expr,
        head: Named,
        m: Expr,
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let int = |n| ctx.integer(Integer::from_i64(n));
        let rat = |p, q| Rational::from_i128_ratio(p, q);
        let u = ctx.add(int(1)?, ctx.multiply(int(-1)?, m)?)?;
        let probe = self.with_valuation(u, Bound::new(0, 1))?;
        if probe.is_zero_exactly() && head == Named::EllipticSecond {
            return Ok(Series::constant(Coefficient::one()).truncated_to(bound));
        }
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
        let order = (bound.units(probe.denominator) - 1).div_euclid(v);
        let count = (order + 1).max(0);
        if count > 64 {
            return Err(self.no_rule(e));
        }
        let tail = count.checked_mul(v).ok_or_else(|| self.no_rule(e))?;
        let remainder = Series {
            denominator: probe.denominator,
            start: tail,
            order: tail,
            coefficients: Vec::new(),
            logs: 1,
            coefficient_logs: 0,
        };
        if count == 0 {
            return Ok(remainder);
        }
        let log = ctx.construct_builtin(B::Log, &[u])?;
        let l = ctx.add(
            ctx.construct_builtin(B::Log, &[int(4)?])?,
            ctx.multiply(ctx.rational(rat(-1, 2)?)?, log)?,
        )?;
        let mut coefficient = Rational::ONE;
        let mut difference = Rational::from_integer(Integer::ZERO);
        let mut k_terms = Vec::with_capacity(count as usize);
        let mut derivative_terms = Vec::with_capacity(count as usize);
        for j in 0..count {
            ctx.check()?;
            let a = ctx.multiply(
                ctx.rational(coefficient.clone())?,
                ctx.add(l, ctx.rational(difference.negate())?)?,
            )?;
            k_terms.push(a);
            if head == Named::EllipticSecond {
                let b = ctx.rational(coefficient.multiply(&rat(-1, 2)?, ctx.run())?)?;
                derivative_terms.push(ctx.add(ctx.multiply(int(j)?, a)?, b)?);
            }
            // d_{j+1}-d_j = 2/(2j+1) - 1/(j+1).
            let (r, s) = (i128::from(2 * j + 1), i128::from(j + 1));
            difference = difference.add(&rat(1, r * s)?, ctx.run())?;
            coefficient = coefficient.multiply(&rat(r * r, 4 * s * s)?, ctx.run())?;
        }
        let polynomial = |terms: Vec<Expr>| -> Result<Expr, Error> {
            let mut p = int(0)?;
            for a in terms.into_iter().rev() {
                p = ctx.add(a, ctx.multiply(u, p)?)?;
            }
            Ok(p)
        };
        let k = polynomial(k_terms)?;
        let value = if head == Named::EllipticFirst {
            k
        } else {
            let d = ctx.multiply(int(-2)?, ctx.multiply(m, polynomial(derivative_terms)?)?)?;
            ctx.add(ctx.multiply(u, k)?, d)?
        };
        let finite = self.expand(value, bound)?;
        Ok(Series::add(&self.arithmetic, &finite, &remainder)?.truncated_to(bound))
    }
}
