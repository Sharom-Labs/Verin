//! Positive-center Taylor jets for fixed-order cylindrical and spherical
//! Bessel functions. Translation keeps their differential equations sparse.

use verin_kernel::{Error, Expr, Integer};

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use crate::derivative::{bessel::has_connection_formula, named::Named};

impl Expander<'_, '_> {
    pub(super) fn cylindrical_series(
        &mut self,
        e: Expr,
        head: Named,
        x: Expr,
        order: Expr,
        bound: Bound,
    ) -> Result<Series, Error> {
        let leading = self.expand(x, Bound::new(0, 1))?;
        if leading.valuation() != Some(0) {
            return match head {
                Named::BesselJ | Named::BesselI => {
                    self.bessel_first_series(e, head, x, order, bound)
                }
                Named::BesselY | Named::BesselK => {
                    self.bessel_second_series(e, head, x, order, bound)
                }
                _ => self.bessel_composed_origin(e, head, x, order, bound),
            };
        }
        if leading.logs != 0 || leading.coefficient_logs != 0 {
            return Err(self.no_rule(e));
        }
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
        let (center, delta) = self.split_constant(inner, head.name())?;
        match &center {
            Coefficient::Rational(c) if c.signum() > 0 => {}
            _ => return Err(self.no_rule(e)),
        }
        let a = &self.arithmetic;
        let nu = a.read(order)?;
        if !matches!(nu, Coefficient::Rational(_)) {
            return Err(self.no_rule(e));
        }
        let v = delta.valuation().unwrap_or(delta.order);
        let count = if delta.is_zero_exactly() {
            0
        } else {
            (bound.units(delta.denominator) - 1).div_euclid(v).max(0)
        };
        if count > 64 {
            return Err(self.no_rule(e));
        }
        let ctx = self.ctx;
        let c = a.to_expr(&center)?;
        let int = Coefficient::integer;
        let spherical = matches!(head, Named::SphericalJ | Named::SphericalY);
        let modified = matches!(head, Named::BesselI | Named::BesselK);
        let b = if spherical { 2 } else { 1 };
        let eps = if modified { -1 } else { 1 };
        let center2 = a.multiply(&center, &center)?;
        let potential = a.multiply(&nu, &a.add(&nu, &int(b - 1))?)?;
        let shift = a.add(&a.multiply(&int(eps), &center2)?, &a.negate(&potential)?)?;
        let mut coefficients = vec![a.read(head.call(ctx, &[c, order])?)?];
        if count > 0 {
            let adjacent = ctx.add(order, ctx.integer(Integer::ONE)?)?;
            let forward = a.read(head.call(ctx, &[c, adjacent])?)?;
            // F'ν = ν/x · Fν ± Fν+1. Only modified first kind uses +.
            let slope = a.add(
                &a.multiply(&a.divide(&nu, &center)?, &coefficients[0])?,
                &a.multiply(&int(if head == Named::BesselI { 1 } else { -1 }), &forward)?,
            )?;
            coefficients.push(slope);
        }
        let off_diagonal = a.multiply(&int(2 * eps), &center)?;
        for n in 0..count - 1 {
            ctx.check()?;
            // x²F'' + b x F' + (eps x² - ν(ν+b-1))F = 0, x=c+t.
            let at = |k: i64| &coefficients[k as usize];
            let first = a.multiply(&center, &int((n + 1) * (2 * n + b)))?;
            let diag = a.add(&shift, &int(n * (n + b - 1)))?;
            let mut sum = a.add(&a.multiply(&first, at(n + 1))?, &a.multiply(&diag, at(n))?)?;
            if n >= 1 {
                sum = a.add(&sum, &a.multiply(&off_diagonal, at(n - 1))?)?;
            }
            if n >= 2 {
                sum = a.add(&sum, &a.multiply(&int(eps), at(n - 2))?)?;
            }
            let divisor = a.multiply(&int((n + 2) * (n + 1)), &center2)?;
            coefficients.push(a.divide(&a.negate(&sum)?, &divisor)?);
        }
        let mut result = Series::constant(Coefficient::zero());
        for coefficient in coefficients.into_iter().rev() {
            let product = Series::multiply(a, &delta, &result)?.truncated_to(bound);
            result = Series::add(a, &product, &Series::constant(coefficient))?;
        }
        if !delta.is_zero_exactly() {
            let order = (count + 1).checked_mul(v).ok_or_else(|| self.no_rule(e))?;
            let remainder = Series {
                denominator: delta.denominator,
                start: order,
                order,
                coefficients: Vec::new(),
                logs: 0,
                coefficient_logs: 0,
            };
            result = Series::add(a, &result, &remainder)?;
        }
        let theorem = match head {
            Named::BesselJ => "Verin.Rules.derivativeBesselFirstKind",
            Named::BesselY => "Verin.Rules.derivativeBesselSecondKind",
            Named::BesselI => "Verin.Rules.derivativeModifiedBesselFirstKind",
            Named::BesselK => "Verin.Rules.derivativeModifiedBesselSecondKind",
            Named::HankelFirst => "Verin.Rules.derivativeHankelFirstKind",
            Named::HankelSecond => "Verin.Rules.derivativeHankelSecondKind",
            Named::SphericalJ => "Verin.Rules.derivativeSphericalBesselFirstKind",
            Named::SphericalY => "Verin.Rules.derivativeSphericalBesselSecondKind",
            _ => unreachable!(),
        };
        let first_kind = matches!(head, Named::BesselJ | Named::BesselI | Named::SphericalJ);
        if first_kind || has_connection_formula(ctx, head, order)? {
            self.cite(theorem);
        }
        Ok(result.truncated_to(bound))
    }
}
