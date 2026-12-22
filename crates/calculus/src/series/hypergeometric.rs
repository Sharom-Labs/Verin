//! Exact Taylor coefficients of a fixed-parameter pFq at the argument origin.

use super::{
    coefficient::Coefficient,
    expand::Expander,
    truncated::{Bound, Series},
};
use verin_kernel::{BuiltinFunction as B, Error, Expr, Integer, NodeView, Rational};

impl Expander<'_, '_> {
    pub(super) fn hypergeometric_origin(
        &mut self,
        e: Expr,
        args: &[Expr],
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let [z, a, b] = [args[0], args[1], args[2]];
        let read_tuple = |t| {
            let NodeView::Call {
                function,
                arguments,
            } = ctx.view(t)?
            else {
                return Err(self.no_rule(e));
            };
            if function != B::Tuple.id() {
                return Err(self.no_rule(e));
            }
            arguments
                .iter()
                .map(|&x| match self.arithmetic.read(x)? {
                    Coefficient::Rational(q) => Ok(q),
                    _ => Err(self.no_rule(e)),
                })
                .collect::<Result<Vec<_>, Error>>()
        };
        let mut a = read_tuple(a)?;
        let mut b = read_tuple(b)?;
        let termination = |args: &[Rational]| -> Result<Option<i64>, Error> {
            let mut first = None;
            for q in args.iter().filter(|q| q.is_integer() && q.signum() <= 0) {
                let n = q
                    .numerator()
                    .negate()
                    .to_i64()
                    .ok_or_else(|| self.no_rule(e))?;
                first = Some(first.map_or(n, |r: i64| r.min(n)));
            }
            Ok(first)
        };
        let stop = termination(&a)?;
        if (a.len() > b.len() + 1 && stop.is_none())
            || termination(&b)?.is_some_and(|j| stop.is_none_or(|k| k > j))
        {
            return Err(self.no_rule(e));
        }
        let probe = self.with_valuation(z, Bound::new(0, 1))?;
        if probe.is_zero_exactly() {
            return Ok(Series::constant(Coefficient::one()).truncated_to(bound));
        }
        if probe.logs != 0 || probe.coefficient_logs != 0 {
            return Err(self.no_rule(e));
        }
        let v = probe
            .valuation()
            .filter(|v| *v > 0)
            .ok_or_else(|| self.no_rule(e))?;
        let last = (bound.units(probe.denominator) - 1)
            .div_euclid(v)
            .max(0)
            .min(stop.unwrap_or(i64::MAX));
        if last > 128 {
            return Err(self.no_rule(e));
        }
        let mut coef = Rational::ONE;
        let mut coefficients = vec![Coefficient::one()];
        for k in 1..=last {
            ctx.check()?;
            for upper in &mut a {
                coef = coef.multiply(upper, ctx.run())?;
                *upper = upper.add(&Rational::ONE, ctx.run())?;
            }
            for lower in &mut b {
                coef = coef.divide(lower, ctx.run())?;
                *lower = lower.add(&Rational::ONE, ctx.run())?;
            }
            coef = coef.divide(&Rational::from_integer(Integer::from_i64(k)), ctx.run())?;
            coefficients.push(Coefficient::Rational(coef.clone()));
        }
        // Compose directly in the truncated series ring. Constructing a
        // symbolic polynomial first normalizes each Horner expression and
        // then visits all those nodes again during expansion.
        let argument = self.expand(z, bound)?;
        let arithmetic = &self.arithmetic;
        let mut finite = Series::constant(Coefficient::zero());
        for c in coefficients.into_iter().rev() {
            let product = Series::multiply(arithmetic, &argument, &finite)?.truncated_to(bound);
            finite = Series::add(arithmetic, &product, &Series::constant(c))?;
        }
        if stop == Some(last) {
            return Ok(finite.truncated_to(bound));
        }
        let tail = (last + 1).checked_mul(v).ok_or_else(|| self.no_rule(e))?;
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

    /// Build a fixed-parameter origin jet in total-degree shells. Each
    /// shell is a polynomial in the two argument germs, so its valuation
    /// is at least k times the smaller of their positive valuations.
    pub(super) fn appell_origin(
        &mut self,
        e: Expr,
        args: &[Expr],
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let [x, y, a, pair, c] = [args[0], args[1], args[2], args[3], args[4]];
        let NodeView::Call {
            function,
            arguments: [b1, b2],
        } = ctx.view(pair)?
        else {
            return Err(self.no_rule(e));
        };
        if function != B::Tuple.id() {
            return Err(self.no_rule(e));
        }
        let rational = |v| match self.arithmetic.read(v)? {
            Coefficient::Rational(q) => Ok(q),
            _ => Err(self.no_rule(e)),
        };
        let (mut a, mut c) = (rational(a)?, rational(c)?);
        let (b1, b2) = (rational(*b1)?, rational(*b2)?);
        let termination = |v: &Rational| -> Result<Option<i64>, Error> {
            if !v.is_integer() || v.signum() > 0 {
                return Ok(None);
            }
            Ok(Some(
                v.numerator()
                    .negate()
                    .to_i64()
                    .ok_or_else(|| self.no_rule(e))?,
            ))
        };
        let axes = match (termination(&b1)?, termination(&b2)?) {
            (Some(m), Some(n)) => Some(m.checked_add(n).ok_or_else(|| self.no_rule(e))?),
            _ => None,
        };
        let stop = termination(&a)?.into_iter().chain(axes).min();
        if termination(&c)?.is_some_and(|j| stop.is_none_or(|k| k > j)) {
            return Err(self.no_rule(e));
        }
        let mut valuations = Vec::with_capacity(2);
        let origin = Bound::new(0, 1);
        for z in [x, y] {
            let probe = self.with_valuation(z, origin)?;
            if probe.is_zero_exactly() {
                continue;
            }
            if probe.logs != 0 || probe.coefficient_logs != 0 {
                return Err(self.no_rule(e));
            }
            let v = probe
                .valuation()
                .filter(|v| *v > 0)
                .ok_or_else(|| self.no_rule(e))?;
            valuations.push(Bound::new(v, probe.denominator));
        }
        let Some(v) = valuations.into_iter().min_by(|l, r| {
            (i128::from(l.numerator) * i128::from(r.denominator))
                .cmp(&(i128::from(r.numerator) * i128::from(l.denominator)))
        }) else {
            return Ok(Series::constant(Coefficient::one()).truncated_to(bound));
        };
        let last = (bound.units(v.denominator) - 1)
            .div_euclid(v.numerator)
            .max(0)
            .min(stop.unwrap_or(i64::MAX));
        if last > 64 {
            return Err(self.no_rule(e));
        }
        let int = |n| ctx.integer(Integer::from_i64(n));
        let xy = ctx.multiply(x, y)?;
        let x_plus_y = ctx.add(x, y)?;
        let first = ctx.add(
            ctx.multiply(ctx.rational(b1.clone())?, x)?,
            ctx.multiply(ctx.rational(b2.clone())?, y)?,
        )?;
        let bsum = b1.add(&b2, ctx.run())?;
        let mut factor = Rational::ONE;
        let mut previous = int(0)?;
        let mut shell = int(1)?;
        let mut polynomial = shell;
        for n in 1..=last {
            ctx.check()?;
            let step = ctx.add(first, ctx.multiply(int(n - 1)?, x_plus_y)?)?;
            let cancel = bsum.add(&Rational::from_integer(Integer::from_i64(n - 2)), ctx.run())?;
            let forward = ctx.multiply(step, shell)?;
            let backward =
                ctx.multiply(ctx.rational(cancel.negate())?, ctx.multiply(xy, previous)?)?;
            let numerator = ctx.add(forward, backward)?;
            let next = ctx.multiply(
                ctx.rational(Rational::from_i128_ratio(1, i128::from(n))?)?,
                numerator,
            )?;
            previous = shell;
            shell = next;
            factor = factor.multiply(&a, ctx.run())?.divide(&c, ctx.run())?;
            a = a.add(&Rational::ONE, ctx.run())?;
            c = c.add(&Rational::ONE, ctx.run())?;
            polynomial = ctx.add(
                polynomial,
                ctx.multiply(ctx.rational(factor.clone())?, shell)?,
            )?;
        }
        let expansion = self.expand(polynomial, bound)?;
        if stop == Some(last) {
            return Ok(expansion.truncated_to(bound));
        }
        let tail = (last + 1)
            .checked_mul(v.numerator)
            .ok_or_else(|| self.no_rule(e))?;
        let remainder = Series {
            denominator: v.denominator,
            start: tail,
            order: tail,
            coefficients: vec![],
            logs: 0,
            coefficient_logs: 0,
        };
        Ok(Series::add(&self.arithmetic, &expansion, &remainder)?.truncated_to(bound))
    }
}
