//! Jacobi jets from the polynomial differential system and quarter-period
//! translations. At zero the seeds are exact scalars.

use verin_kernel::{Error, ErrorKind, Expr, Integer, Rational};

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use crate::derivative::named::Named;

impl Expander<'_, '_> {
    pub(super) fn jacobi_series(
        &mut self,
        e: Expr,
        head: Named,
        x: Expr,
        m: Expr,
        bound: Bound,
    ) -> Result<Series, Error> {
        let Coefficient::Rational(m) = self.arithmetic.read(m)? else {
            return Err(self.no_rule(e));
        };
        if m.signum() < 0 || m > Rational::ONE {
            return Err(self.no_rule(e));
        }
        let argument = x;
        let x = self.expand(
            argument,
            if bound.numerator < 0 {
                Bound::new(0, 1)
            } else {
                bound
            },
        )?;
        if x.logs != 0 || x.coefficient_logs != 0 {
            return Err(self.no_rule(e));
        }
        let (center, x) = self.split_constant(x, head.name())?;
        let Coefficient::Rational(center) = center else {
            return self.jacobi_imaginary_quarter_period(e, head, argument, &center, &m, bound);
        };
        let v = x.valuation().unwrap_or(x.order);
        let count = if x.is_zero_exactly() {
            0
        } else {
            (bound.units(x.denominator) - 1).div_euclid(v).max(0)
        };
        if count > 64 {
            return Err(self.no_rule(e));
        }
        let a = &self.arithmetic;
        let [s0, c0, d0, a0] = if center.is_zero() {
            [
                Coefficient::zero(),
                Coefficient::one(),
                Coefficient::one(),
                Coefficient::zero(),
            ]
        } else {
            let point = self.ctx.rational(center)?;
            let parameter = self.ctx.rational(m.clone())?;
            let value = |f: Named| a.read(f.call(self.ctx, &[point, parameter])?);
            [
                value(Named::JacobiSn)?,
                value(Named::JacobiCn)?,
                value(Named::JacobiDn)?,
                if head == Named::JacobiAmplitude {
                    value(head)?
                } else {
                    Coefficient::zero()
                },
            ]
        };
        let m = Coefficient::Rational(m.negate());
        let (mut sn, mut cn, mut dn, mut am) = (vec![s0], vec![c0], vec![d0], vec![a0]);
        let product = |u: &[Coefficient], v: &[Coefficient]| -> Result<Coefficient, Error> {
            let mut acc = Coefficient::zero();
            for (u, v) in u.iter().zip(v.iter().rev()) {
                self.ctx.check()?;
                acc = a.add(&acc, &a.multiply(u, v)?)?;
            }
            Ok(acc)
        };
        for k in 1..=count {
            let s = a.divide_integer(&product(&cn, &dn)?, k)?;
            let c = a.divide_integer(&a.negate(&product(&sn, &dn)?)?, k)?;
            let d = a.divide_integer(&a.multiply(&m, &product(&sn, &cn)?)?, k)?;
            am.push(a.divide_integer(dn.last().expect("constant coefficient"), k)?);
            sn.push(s);
            cn.push(c);
            dn.push(d);
        }
        let coefficients = match head {
            Named::JacobiSn => sn,
            Named::JacobiCn => cn,
            Named::JacobiDn => dn,
            Named::JacobiAmplitude => am,
            _ => unreachable!(),
        };
        let mut result = Series::constant(Coefficient::zero());
        for k in coefficients.into_iter().rev() {
            let p = Series::multiply(a, &x, &result)?.truncated_to(bound);
            result = Series::add(a, &p, &Series::constant(k))?;
        }
        if !x.is_zero_exactly() {
            let order = (count + 1) * v;
            result = Series::add(
                a,
                &result,
                &Series {
                    denominator: x.denominator,
                    start: order,
                    order,
                    coefficients: Vec::new(),
                    logs: 0,
                    coefficient_logs: 0,
                },
            )?;
        }
        self.cite(match head {
            Named::JacobiSn => "Verin.Rules.derivativeJacobiSn",
            Named::JacobiCn => "Verin.Rules.derivativeJacobiCn",
            Named::JacobiDn => "Verin.Rules.derivativeJacobiDn",
            Named::JacobiAmplitude => "Verin.Rules.derivativeJacobiAmplitude",
            _ => unreachable!(),
        });
        Ok(result.truncated_to(bound))
    }

    /// Shift through the poles ±iK(1−m). The principal positive root
    /// k=sqrt(m) and the odd origin of sn fix the Laurent normalization.
    fn jacobi_imaginary_quarter_period(
        &mut self,
        e: Expr,
        head: Named,
        x: Expr,
        center: &Coefficient,
        m: &Rational,
        bound: Bound,
    ) -> Result<Series, Error> {
        if m.signum() <= 0 || *m >= Rational::ONE || head == Named::JacobiAmplitude {
            return Err(self.no_rule(e));
        }
        let ctx = self.ctx;
        let i = ctx.registry().function("I").ok_or_else(|| {
            Error::new(ErrorKind::Internal, "the imaginary unit is not registered")
        })?;
        let i = ctx.construct(i, &[])?;
        let complementary = ctx.rational(Rational::ONE.add(&m.negate(), ctx.run())?)?;
        let k_prime = Named::EllipticFirst.call(ctx, &[complementary])?;
        let upper = ctx.multiply(i, k_prime)?;
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let lower = ctx.multiply(minus, upper)?;
        let (pole, phase) = if *center == self.arithmetic.read(upper)? {
            (upper, ctx.multiply(minus, i)?)
        } else if *center == self.arithmetic.read(lower)? {
            (lower, i)
        } else {
            return Err(self.no_rule(e));
        };
        let w = ctx.add(x, ctx.multiply(minus, pole)?)?;
        let m = ctx.rational(m.clone())?;
        let args = &[w, m];
        let sn = Named::JacobiSn.call(ctx, args)?;
        let numerator = match head {
            Named::JacobiSn => ctx.integer(Integer::ONE)?,
            Named::JacobiCn => ctx.multiply(phase, Named::JacobiDn.call(ctx, args)?)?,
            Named::JacobiDn => ctx.multiply(phase, Named::JacobiCn.call(ctx, args)?)?,
            _ => unreachable!(),
        };
        let denominator = if head == Named::JacobiDn {
            sn
        } else {
            let half = ctx.rational(Rational::from_i128_ratio(1, 2)?)?;
            ctx.multiply(ctx.power(m, half)?, sn)?
        };
        self.expand(
            ctx.multiply(numerator, ctx.power(denominator, minus)?)?,
            bound,
        )
    }
}
