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
            Some(phi) => ctx.construct_builtin(B::Sin, &[phi])?,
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
        if initial.logs != 0
            || initial.coefficient_logs != 0
            || !self.constant_part(&initial, head.name())?.is_zero()
        {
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
}
