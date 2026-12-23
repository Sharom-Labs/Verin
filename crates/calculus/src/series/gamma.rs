//! Local Taylor jets of the complete gamma family, and recurrence across
//! meromorphic poles. The logarithm is never continued across its slit.

use verin_kernel::{BuiltinFunction, Error, Expr, Integer, NodeView, Rational};

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use crate::derivative::named::Named;

impl Expander<'_, '_> {
    pub(super) fn complete_gamma_series(
        &mut self,
        e: Expr,
        head: Named,
        args: &[Expr],
        bound: Bound,
    ) -> Result<Series, Error> {
        let x = args[0];
        let ctx = self.ctx;
        let order = match args.get(1) {
            None => 0,
            Some(&n) => match ctx.view(n)? {
                NodeView::Integer(n) => n.to_i64().filter(|n| (0..=128).contains(n)),
                _ => None,
            }
            .ok_or_else(|| self.no_rule(e))?,
        };
        let probe = self.expand(x, Bound::new(0, 1))?;
        let Coefficient::Rational(point) = self.constant_part(&probe, head.name())? else {
            return Err(self.no_rule(e));
        };
        if head == Named::LogGamma && point.signum() <= 0 {
            if point.signum() < 0 {
                return self.lateral_log_gamma(e, x, point, bound);
            }
            if !self.place.one_sided() {
                return Err(self.no_rule(e));
            }
            let approach = self.with_valuation(x, bound)?;
            if approach.valuation().is_none_or(|v| v <= 0) {
                return Err(self.no_rule(e));
            }
            if !self.arithmetic.is_positive(&approach.coefficients[0])? {
                return self.lateral_log_gamma(e, x, point, bound);
            }
            let shifted = ctx.add(x, ctx.integer(Integer::ONE)?)?;
            let regular = self.expand(head.call(ctx, &[shifted])?, bound)?;
            let log = self.logarithm_of(x, bound)?.negate(&self.arithmetic)?;
            self.cite("Verin.Rules.logGammaShift");
            return Series::add(&self.arithmetic, &regular, &log);
        }
        if point.is_integer() && point.signum() <= 0 {
            let shift = point
                .numerator()
                .to_i64()
                .filter(|n| (-128..=0).contains(n))
                .map(|n| 1 - n)
                .ok_or_else(|| self.no_rule(e))?;
            let int = |n| ctx.integer(Integer::from_i64(n));
            let shifted = ctx.add(x, int(shift)?)?;
            if head == Named::GammaFunction {
                self.cite("Verin.Rules.gammaShiftOffPoles");
                let mut value = head.call(ctx, &[shifted])?;
                for k in 0..shift {
                    ctx.check()?;
                    let factor = ctx.add(x, int(k)?)?;
                    value = ctx.multiply(value, ctx.power(factor, int(-1)?)?)?;
                }
                return self.expand(value, bound);
            }
            self.cite("Verin.Rules.polygammaShiftOffPoles");
            let sign = if order % 2 == 0 { -1 } else { 1 };
            let mut factor = Integer::from_i64(sign);
            for k in 2..=order {
                factor = factor.multiply(&Integer::from_i64(k), ctx.run())?;
            }
            let coefficient = ctx.integer(factor)?;
            let mut value = head.call(ctx, &[shifted, int(order)?])?;
            for k in 0..shift {
                ctx.check()?;
                let term = ctx.power(ctx.add(x, int(k)?)?, int(-1 - order)?)?;
                value = ctx.add(value, ctx.multiply(coefficient, term)?)?;
            }
            return self.expand(value, bound);
        }
        self.gamma_regular_jet(x, head, point, order, bound)
    }

    /// Continue the shift formula to a negative real center through a
    /// certified half-plane. Each negative factor contributes its own
    /// signed iπ, including when gamma's principal logarithm would wrap.
    fn lateral_log_gamma(
        &mut self,
        e: Expr,
        x: Expr,
        point: Rational,
        bound: Bound,
    ) -> Result<Series, Error> {
        if !self.place.one_sided() {
            return Err(self.no_rule(e));
        }
        let (Some(n), Some(d)) = (point.numerator().to_i64(), point.denominator().to_i64()) else {
            return Err(self.no_rule(e));
        };
        let floor = n.div_euclid(d);
        if floor < -128 {
            return Err(self.no_rule(e));
        }
        let shift = 1 - floor;
        let ctx = self.ctx;
        let int = |n| ctx.integer(Integer::from_i64(n));
        let delta = ctx.add(x, ctx.rational(point.negate())?)?;
        let approach = self.with_valuation(delta, Bound::new(0, 1))?;
        if approach.valuation().is_none_or(|v| v <= 0)
            || approach.logs != 0
            || approach.coefficient_logs != 0
        {
            return Err(self.no_rule(e));
        }
        let imaginary = ctx
            .registry()
            .function("imaginary_part")
            .expect("registered imaginary part");
        let leading = self.arithmetic.to_expr(&approach.coefficients[0])?;
        let component = self
            .arithmetic
            .read(ctx.construct(imaginary, &[leading])?)?;
        let side = if self.arithmetic.is_positive(&component)? {
            1
        } else if self
            .arithmetic
            .is_positive(&self.arithmetic.negate(&component)?)?
        {
            -1
        } else {
            // A real leading term does not decide which side of the slit
            // the path follows. Do not silently choose a boundary value.
            return Err(self.no_rule(e));
        };
        let log = |z| ctx.construct_builtin(BuiltinFunction::Log, &[z]);
        let i_pi = log(int(-1)?)?;
        let shifted = ctx.add(x, int(shift)?)?;
        let mut expression = Named::LogGamma.call(ctx, &[shifted])?;
        for k in 0..shift {
            ctx.check()?;
            let factor = ctx.add(x, int(k)?)?;
            let value = if k < -floor {
                // Near a negative factor, Log(factor)=Log(-factor) ± iπ.
                ctx.add(
                    log(ctx.multiply(int(-1)?, factor)?)?,
                    ctx.multiply(int(side)?, i_pi)?,
                )?
            } else if point.is_integer() {
                // The vanishing factor is in the certified half-plane.
                // Rotate it to the right half-plane before taking its log.
                let imaginary = ctx
                    .registry()
                    .function("I")
                    .expect("registered imaginary unit");
                let rotation = ctx.multiply(int(-side)?, ctx.construct(imaginary, &[])?)?;
                let angle = ctx.rational(Rational::from_i128_ratio(i128::from(side), 2)?)?;
                ctx.add(
                    log(ctx.multiply(rotation, factor)?)?,
                    ctx.multiply(angle, i_pi)?,
                )?
            } else {
                log(factor)?
            };
            expression = ctx.add(expression, ctx.multiply(int(-1)?, value)?)?;
        }
        self.cite("Verin.Rules.logGammaShift");
        self.expand(expression, bound)
    }

    /// The shape recurrence gives an entire exponential polynomial for
    /// positive integers. For nonpositive integer upper shapes, the
    /// generalized exponential integral supplies the logarithmic germ.
    pub(super) fn incomplete_gamma_series(
        &mut self,
        e: Expr,
        head: Named,
        args: &[Expr],
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let [x, shape] = [args[0], args[1]];
        if let Coefficient::Rational(a) = self.arithmetic.read(shape)?
            && (!a.is_integer() || (head == Named::GammaUpper && a.signum() <= 0))
        {
            let probe = self.expand(x, Bound::new(0, 1))?;
            if let Coefficient::Rational(c) = self.constant_part(&probe, head.name())?
                && c.signum() > 0
            {
                return self.incomplete_gamma_regular(e, head, [x, shape], [a, c], bound);
            }
        }
        let NodeView::Integer(n) = ctx.view(shape)? else {
            return self.incomplete_gamma_puiseux(e, head, x, shape, bound);
        };
        let n = n
            .to_i64()
            .filter(|n| (-127..=128).contains(n))
            .ok_or_else(|| self.no_rule(e))?;
        if n <= 0 {
            if head != Named::GammaUpper {
                return Err(self.no_rule(e));
            }
            let order = ctx.integer(Integer::from_i64(1 - n))?;
            let generalized = Named::GeneralizedExponentialIntegral.call(ctx, &[x, order])?;
            // Γ(n,x) = x^n E_(1−n)(x). The E-series checks the real,
            // positive approach before resolving the logarithm branch.
            return self.expand(ctx.multiply(ctx.power(x, shape)?, generalized)?, bound);
        }
        let one = ctx.integer(Integer::ONE)?;
        let mut polynomial = one;
        for k in (1..n).rev() {
            let reciprocal = ctx.rational(Rational::from_i128_ratio(1, i128::from(k))?)?;
            polynomial = ctx.add(one, ctx.multiply(reciprocal, ctx.multiply(x, polynomial)?)?)?;
            ctx.check()?;
        }
        self.cite("Verin.Rules.gammaUpperOne");
        if n > 1 {
            self.cite("Verin.Rules.gammaUpperNaturalShift");
        }
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        let exponential =
            ctx.construct_builtin(BuiltinFunction::Exp, &[ctx.multiply(minus_one, x)?])?;
        let complete = Named::GammaFunction.call(ctx, &[shape])?;
        let upper = ctx.multiply(complete, ctx.multiply(polynomial, exponential)?)?;
        let expression = if head == Named::GammaUpper {
            upper
        } else {
            self.cite("Verin.Rules.gammaLowerComplement");
            ctx.add(complete, ctx.multiply(minus_one, upper)?)?
        };
        self.expand(expression, bound)
    }

    /// At a positive center c, the signed argument derivative is
    /// f(c+w)=±(c+w)^(a−1) exp(−c−w). If b_k are the Taylor
    /// coefficients normalized by f(c), then (c+w)f'=(a−1−c−w)f
    /// gives c(k+1)b_(k+1)=(a−1−c−k)b_k−b_(k−1).
    fn incomplete_gamma_regular(
        &mut self,
        e: Expr,
        head: Named,
        [x, shape]: [Expr; 2],
        [a, c]: [Rational; 2],
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let run = ctx.run();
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
        let (_, delta) = self.split_constant(inner, head.name())?;
        let center = ctx.rational(c.clone())?;
        let constant = self.arithmetic.read(head.call(ctx, &[center, shape])?)?;
        if delta.is_zero_exactly() {
            return Ok(Series::constant(constant).truncated_to(bound));
        }
        let v = delta.valuation().unwrap_or(delta.order);
        if v <= 0 {
            return Err(self.no_rule(e));
        }
        let count = (bound.units(delta.denominator) - 1).div_euclid(v).max(0);
        if count > 128 {
            return Err(self.no_rule(e));
        }
        let shift = a.add(&Rational::ONE.negate(), run)?;
        let negative = ctx.rational(c.negate())?;
        let exponential = ctx.construct_builtin(BuiltinFunction::Exp, &[negative])?;
        let mut scale = ctx.multiply(
            ctx.power(center, ctx.rational(shift.clone())?)?,
            exponential,
        )?;
        if head == Named::GammaUpper {
            scale = ctx.multiply(ctx.integer(Integer::from_i64(-1))?, scale)?;
        }
        let arithmetic = &self.arithmetic;
        let scale = arithmetic.read(scale)?;
        let offset = shift.add(&c.negate(), run)?;
        let mut previous = Rational::ZERO;
        let mut current = Rational::ONE;
        let mut coefficients = vec![constant];
        for k in 1..=count {
            ctx.check()?;
            let n = Rational::from_integer(Integer::from_i64(k));
            let coefficient = Coefficient::Rational(current.divide(&n, run)?);
            coefficients.push(arithmetic.multiply(&scale, &coefficient)?);
            if k != count {
                let multiplier =
                    offset.add(&Rational::from_integer(Integer::from_i64(1 - k)), run)?;
                let numerator = multiplier
                    .multiply(&current, run)?
                    .add(&previous.negate(), run)?;
                let next = numerator.divide(&c.multiply(&n, run)?, run)?;
                previous = current;
                current = next;
            }
        }
        let mut series = Series::constant(Coefficient::zero());
        for coefficient in coefficients.into_iter().rev() {
            let product = Series::multiply(arithmetic, &delta, &series)?.truncated_to(bound);
            series = Series::add(arithmetic, &product, &Series::constant(coefficient))?;
        }
        let order = (count + 1).checked_mul(v).ok_or_else(|| self.no_rule(e))?;
        let remainder = Series {
            denominator: delta.denominator,
            start: order,
            order,
            coefficients: Vec::new(),
            logs: 0,
            coefficient_logs: 0,
        };
        let result = Series::add(arithmetic, &series, &remainder)?.truncated_to(bound);
        self.cite(if head == Named::GammaUpper {
            "Verin.Rules.derivativeGammaUpper"
        } else {
            "Verin.Rules.derivativeGammaLower"
        });
        Ok(result)
    }

    /// At the origin, integrate the convergent exponential series in the
    /// argument: x^a sum_k (-x)^k / (k! (k+a)). The constant is fixed by
    /// the endpoint for positive shapes and by continuation in a elsewhere.
    fn incomplete_gamma_puiseux(
        &mut self,
        e: Expr,
        head: Named,
        x: Expr,
        shape: Expr,
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let Coefficient::Rational(a) = self.arithmetic.read(shape)? else {
            return Err(self.no_rule(e));
        };
        let (Some(r), Some(s)) = (a.numerator().to_i64(), a.denominator().to_i64()) else {
            return Err(self.no_rule(e));
        };
        if s <= 1 || s > 1024 || r.unsigned_abs() > 1024 || !self.place.one_sided() {
            return Err(self.no_rule(e));
        }
        let x_series = self.with_valuation(x, Bound::new(0, 1))?;
        let v = x_series.start;
        if x_series.valuation().is_none()
            || v <= 0
            || !self.arithmetic.is_positive(&x_series.coefficients[0])?
        {
            return Err(self.no_rule(e));
        }
        let q = x_series
            .denominator
            .checked_mul(s)
            .ok_or_else(|| self.no_rule(e))?;
        let d = i128::from(bound.denominator);
        let leading = i128::from(v) * i128::from(r);
        let step = i128::from(v) * i128::from(s);
        let top = i128::from(bound.numerator) * i128::from(q) - leading * d;
        let count = (top.div_euclid(step * d) + 1).max(0);
        if count > 256 {
            return Err(self.no_rule(e));
        }
        let order = i64::try_from(leading + step * count).map_err(|_| self.no_rule(e))?;
        let remainder = Series {
            denominator: q,
            start: order,
            order,
            coefficients: Vec::new(),
            logs: 0,
            coefficient_logs: 0,
        };
        let mut polynomial = ctx.integer(Integer::ZERO)?;
        if count > 0 {
            let mut coefficients = Vec::with_capacity(count as usize);
            let mut factorial = Integer::ONE;
            for k in 0..count as i64 {
                ctx.check()?;
                if k > 1 {
                    factorial = factorial.multiply(&Integer::from_i64(k), ctx.run())?;
                }
                let denominator = factorial.multiply(&Integer::from_i64(r + s * k), ctx.run())?;
                let signed = Integer::from_i64(if k % 2 == 0 { s } else { -s });
                coefficients.push(ctx.rational(Rational::new(signed, denominator, ctx.run())?)?);
            }
            for term in coefficients.into_iter().rev() {
                polynomial = ctx.add(term, ctx.multiply(x, polynomial)?)?;
            }
        }
        let lower = if count == 0 {
            remainder
        } else {
            let finite = self.expand(ctx.multiply(ctx.power(x, shape)?, polynomial)?, bound)?;
            Series::add(&self.arithmetic, &finite, &remainder)?
        };
        if head == Named::GammaLower {
            return Ok(lower.truncated_to(bound));
        }
        self.cite("Verin.Rules.gammaLowerComplement");
        let complete = Named::GammaFunction.call(ctx, &[shape])?;
        let constant = Series::constant(self.arithmetic.read(complete)?);
        Ok(Series::add(
            &self.arithmetic,
            &constant,
            &lower.negate(&self.arithmetic)?,
        )?
        .truncated_to(bound))
    }

    fn gamma_regular_jet(
        &mut self,
        x: Expr,
        head: Named,
        point: Rational,
        order: i64,
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let at = ctx.rational(point)?;
        let int = |n| ctx.integer(Integer::from_i64(n));
        let inner = self.expand(
            x,
            if bound.units(1) < 1 {
                Bound::new(0, 1)
            } else {
                bound
            },
        )?;
        if inner.logs != 0 || inner.coefficient_logs != 0 {
            return Err(self.no_rule(x));
        }
        let (constant, delta) = self.split_constant(inner, head.name())?;
        debug_assert_eq!(constant, self.arithmetic.read(at)?);
        let valuation = delta.valuation().unwrap_or(delta.order);
        let powers = if delta.is_zero_exactly() {
            0
        } else {
            (bound.units(delta.denominator) - 1)
                .div_euclid(valuation)
                .max(0)
        };
        let constant = match head {
            Named::GammaFunction => Coefficient::zero(),
            Named::LogGamma => self.arithmetic.read(head.call(ctx, &[at])?)?,
            Named::Polygamma => self.arithmetic.read(head.call(ctx, &[at, int(order)?])?)?,
            _ => unreachable!(),
        };
        let mut coefficients = vec![constant];
        let mut factorial = Integer::ONE;
        for k in 1..=powers {
            ctx.check()?;
            factorial = factorial.multiply(&Integer::from_i64(k), ctx.run())?;
            let n = if head == Named::Polygamma {
                order + k
            } else {
                k - 1
            };
            let value = Named::Polygamma.call(ctx, &[at, int(n)?])?;
            let scale = Rational::new(Integer::ONE, factorial.clone(), ctx.run())?;
            coefficients.push(
                self.arithmetic
                    .multiply(&self.arithmetic.read(value)?, &Coefficient::Rational(scale))?,
            );
        }
        let a = &self.arithmetic;
        let mut series = Series::constant(Coefficient::zero());
        for c in coefficients.into_iter().rev() {
            let prod = Series::multiply(a, &delta, &series)?.truncated_to(bound);
            series = Series::add(a, &prod, &Series::constant(c))?;
        }
        if !delta.is_zero_exactly() {
            // A Taylor jet of a holomorphic function has a remainder even
            // when its inner series is an exact polynomial.
            let order = (powers + 1) * valuation;
            series = Series::add(
                a,
                &series,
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
        match head {
            Named::GammaFunction => {
                self.cite("Verin.Rules.derivativeGammaFunction");
                self.cite("Verin.Rules.derivativePolygamma");
                let scale = self.arithmetic.read(head.call(ctx, &[at])?)?;
                self.exponential(series, bound)?
                    .scale(&self.arithmetic, &scale)
            }
            Named::LogGamma => {
                self.cite("Verin.Rules.derivativeLogGamma");
                self.cite("Verin.Rules.derivativePolygamma");
                Ok(series.truncated_to(bound))
            }
            Named::Polygamma => {
                self.cite("Verin.Rules.derivativePolygamma");
                Ok(series.truncated_to(bound))
            }
            _ => unreachable!(),
        }
    }
}
