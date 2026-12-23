//! Argument jets of the Lerch transcendent on its defining disk.

use verin_kernel::{Error, Expr, Integer, Rational};

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use crate::derivative::named::Named;

impl Expander<'_, '_> {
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
        if zp.valuation() == Some(0) {
            if self.constant_part(&zp, "lerch_transcendent")?.is_one() {
                return self.lerch_at_one(e, [z, s, a], bound);
            }
            return self.lerch_regular(e, [z, s, a], bound);
        }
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

    fn lerch_regular(
        &mut self,
        e: Expr,
        [z, s, a]: [Expr; 3],
        bound: Bound,
    ) -> Result<Series, Error> {
        let arithmetic = &self.arithmetic;
        let (Coefficient::Rational(_), Coefficient::Rational(shift)) =
            (arithmetic.read(s)?, arithmetic.read(a)?)
        else {
            return Err(self.no_rule(e));
        };
        if shift.signum() <= 0 {
            return Err(self.no_rule(e));
        }
        let inner = self.expand(
            z,
            if bound.numerator < 0 {
                Bound::new(0, 1)
            } else {
                bound
            },
        )?;
        if inner.logs != 0 || inner.coefficient_logs != 0 {
            return Err(self.no_rule(e));
        }
        let (center, delta) = self.split_constant(inner, "lerch_transcendent")?;
        let Coefficient::Rational(point) = &center else {
            return Err(self.no_rule(e));
        };
        if *point >= Rational::ONE || *point <= Rational::ONE.negate() || point.is_zero() {
            return Err(self.no_rule(e));
        }
        let v = delta.valuation().unwrap_or(delta.order);
        let count = if delta.is_zero_exactly() {
            0
        } else {
            (bound.units(delta.denominator) - 1).div_euclid(v).max(0)
        };
        if count > 32 {
            return Err(self.no_rule(e));
        }
        let ctx = self.ctx;
        let arithmetic = &self.arithmetic;
        let at = arithmetic.to_expr(&center)?;
        let mut shifted_values = Vec::with_capacity(count as usize + 1);
        let mut coefficients = Vec::with_capacity(count as usize + 1);
        let mut weights = vec![Coefficient::one()];
        // The kth derivative of z^n brings (n)(n-1)…(n-k+1)/z^k.
        // With X=n+a the normalized polynomial P_k is obtained from the
        // preceding one by multiplying by (X-a-k+1)/(k*z0). A power X^j
        // shifts the order of the original sum by −j without moving a.
        for k in 0..=count {
            ctx.check()?;
            let order = ctx.add(s, ctx.integer(Integer::from_i64(-k))?)?;
            shifted_values.push(arithmetic.read(Named::Lerch.call(ctx, &[at, order, a])?)?);
            if k > 0 {
                let offset = arithmetic.add(
                    &Coefficient::Rational(shift.clone()),
                    &Coefficient::integer(k - 1),
                )?;
                let scale = arithmetic.multiply(&center, &Coefficient::integer(k))?;
                let mut next = vec![Coefficient::zero(); weights.len() + 1];
                for (j, p) in weights.iter().enumerate() {
                    ctx.check()?;
                    let monomial = arithmetic.divide(p, &scale)?;
                    next[j] = arithmetic.add(
                        &next[j],
                        &arithmetic.negate(&arithmetic.multiply(&monomial, &offset)?)?,
                    )?;
                    next[j + 1] = monomial;
                }
                weights = next;
            }
            let mut coefficient = Coefficient::zero();
            for (p, value) in weights.iter().zip(&shifted_values) {
                coefficient = arithmetic.add(&coefficient, &arithmetic.multiply(p, value)?)?;
            }
            coefficients.push(coefficient);
        }
        let mut result = Series::constant(Coefficient::zero());
        for coefficient in coefficients.into_iter().rev() {
            let rest = Series::multiply(arithmetic, &delta, &result)?.truncated_to(bound);
            result = Series::add(arithmetic, &rest, &Series::constant(coefficient))?;
        }
        if !delta.is_zero_exactly() {
            let order = (count + 1).checked_mul(v).ok_or_else(|| self.no_rule(e))?;
            result = Series::add(
                arithmetic,
                &result,
                &Series {
                    denominator: delta.denominator,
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
