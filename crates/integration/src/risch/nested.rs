//! Recursive coefficient fields. Each adjunction must pass a
//! no-new-constants test before its reduction can prove anything.
use super::*;
mod bounded;
mod coordinates;
mod independent;
mod limited;
mod log_derivative;
mod shifted;
use crate::polynomial::Pair;
use tower::{Decision, Obstruction, Partition, Tower};
use verin_kernel::StandardDomain;
use verin_polynomials::{Monomial, MultivariateIntegerPolynomial as Multi};

pub(super) struct Lower<'c, 'w> {
    qx: K<'c, 'w>,
    axis: usize,
    t: Expr,
    parameters: Vec<Expr>,
    h: F,
    argument: F,
    exp: bool,
    previous: Option<Box<Lower<'c, 'w>>>,
}

impl Lower<'_, '_> {
    /// An exact constant has primitive c*x in every admitted field.
    fn constant_primitive(&self, upper: &K<'_, '_>, c: &F) -> Result<Option<F>, Error> {
        if upper.is_zero(c) {
            return Ok(Some(upper.zero()));
        }
        if !upper.is_constant(c) {
            return Ok(None);
        }
        let mut base = self;
        while let Some(previous) = &base.previous {
            base = previous;
        }
        let x = base.parameters[0];
        let index = self
            .parameters
            .partition_point(|p| upper.ctx.compare(*p, x).is_lt());
        let axis = index + usize::from(index >= self.axis);
        upper.multiply(c, &upper.parameter(axis)?).map(Some)
    }

    fn coefficients(&self, poly: &Multi) -> Result<P, Error> {
        let mut groups = Vec::<Vec<_>>::new();
        for (m, c) in poly.terms() {
            let powers = m.exponents();
            let j = powers[self.axis] as usize;
            if groups.len() <= j {
                groups.resize_with(j + 1, Vec::new);
            }
            let mut exponents = powers.to_vec();
            exponents.remove(self.axis);
            groups[j].push((Monomial::new(exponents), c.clone()));
        }
        let k = &self.qx;
        let one = k.one();
        let cs = groups
            .into_iter()
            .map(|terms| {
                let numerator =
                    Multi::new(k.count, poly.order(), terms).map_err(crate::polynomial_error)?;
                k.polynomial_fraction(numerator, one.denominator.clone())
            })
            .collect::<Result<_, _>>()?;
        Ok(P::new(k, cs))
    }

    fn parts(&self, value: &F) -> Result<Pair<F>, Error> {
        rational::lowest_terms(
            &self.qx,
            &self.coefficients(&value.numerator)?,
            &self.coefficients(&value.denominator)?,
        )
    }

    fn promote(&self, k: &K<'_, '_>, value: &F) -> Result<F, Error> {
        let polynomial = |poly: &Multi| {
            let terms = poly
                .terms()
                .iter()
                .map(|(m, c)| {
                    let mut powers = m.exponents().to_vec();
                    powers.insert(self.axis, 0);
                    (Monomial::new(powers), c.clone())
                })
                .collect();
            Multi::new(k.count, poly.order(), terms).map_err(crate::polynomial_error)
        };
        k.polynomial_fraction(
            polynomial(&value.numerator)?,
            polynomial(&value.denominator)?,
        )
    }

    fn at(&self, k: &K<'_, '_>, polynomial: &P) -> Result<F, Error> {
        let t = k.parameter(self.axis)?;
        let mut value = k.zero();
        for c in polynomial.coefficients().iter().rev() {
            value = k.add(&k.multiply(&value, &t)?, &self.promote(k, c)?)?;
        }
        Ok(value)
    }

    pub(super) fn derive(&self, k: &K<'_, '_>, value: &F) -> Result<F, Error> {
        if self.previous.is_none() {
            let h = self.promote(k, &self.h)?;
            let ht = if self.exp {
                k.multiply(&h, &k.parameter(self.axis)?)?
            } else {
                h
            };
            return k.add(
                &base::partial(k, value, 1 - self.axis)?,
                &k.multiply(&ht, &base::partial(k, value, self.axis)?)?,
            );
        }
        let n = self.coefficients(&value.numerator)?;
        let d = self.coefficients(&value.denominator)?;
        let dn = self.at(k, &self.derive_polynomial(&n)?)?;
        let dd = self.at(k, &self.derive_polynomial(&d)?)?;
        k.divide(
            &k.subtract(&dn, &k.multiply(value, &dd)?)?,
            &self.at(k, &d)?,
        )
    }

    pub(super) fn derive_polynomial(&self, poly: &P) -> Result<P, Error> {
        let k = &self.qx;
        let d = p::map(k, k, poly, |c| match &self.previous {
            Some(lower) => lower.derive(k, c),
            None => base::derive(k, c),
        })?;
        let dt = P::monomial(k, self.h.clone(), usize::from(self.exp));
        p::add(k, &d, &p::multiply(k, &dt, &p::derivative(k, poly)?)?)
    }

    pub(super) fn exponential(
        &self,
        upper: &K<'_, '_>,
        h: &F,
        f: &F,
    ) -> Result<Option<Result<F, usize>>, Error> {
        self.exponential_with_log(upper, h, f, None)
    }

    fn exponential_with_log(
        &self,
        upper: &K<'_, '_>,
        h: &F,
        f: &F,
        log: Option<&shifted::LogRate<'_>>,
    ) -> Result<Option<Result<F, usize>>, Error> {
        if log.is_none()
            && self.previous.is_some()
            && let Some(solution) = independent::exponential(self, upper, h, f)?
        {
            return Ok(Some(solution));
        }
        let k = &self.qx;
        let (hn, hd) = self.parts(h)?;
        let grows = hn.degree_or_zero() > hd.degree_or_zero();
        let mut lower_log = None;
        let mut shifted_descent = None;
        if !grows
            && !self.exp
            && let Some(log) = log
        {
            let infinity = hn.coefficient(k, hd.degree_or_zero());
            if !k.is_zero(&infinity) {
                match shifted::primitive_infinity(self, &infinity, log)? {
                    shifted::PrimitiveInfinity::Gauge {
                        homogeneous,
                        leading,
                    } => {
                        let homogeneous = self.promote(upper, &homogeneous)?;
                        let leading = self.promote(upper, &leading)?;
                        let argument = upper.divide(log.argument, &leading)?;
                        let log = shifted::LogRate {
                            argument: &argument,
                            scale: log.scale.clone(),
                        };
                        let h = upper.subtract(h, &self.promote(upper, &infinity)?)?;
                        let f = upper.divide(f, &homogeneous)?;
                        return match self.exponential_with_log(upper, &h, &f, Some(&log))? {
                            Some(Ok(y)) => Ok(Some(Ok(upper.multiply(&y, &homogeneous)?))),
                            other => Ok(other),
                        };
                    }
                    shifted::PrimitiveInfinity::Injective(log) => shifted_descent = log,
                    shifted::PrimitiveInfinity::Limit => return Ok(None),
                }
            }
        } else if !grows && !self.exp {
            let previous = self.previous.as_deref();
            let infinity = hn.coefficient(k, hd.degree_or_zero());
            // If an exponent has bounded derivative at primitive infinity,
            // its polynomial part is c*t+u_0. Remove c*Dt by a rational
            // gauge when the required power of the logarithm's argument
            // belongs to the coefficient field.
            let limited = if k.is_zero(&infinity) {
                Decision::Elementary((k.zero(), k.zero()))
            } else {
                match previous {
                    Some(previous) => previous.limited(k, &self.h, &infinity)?,
                    None => match base::limited(k, &self.h, &infinity)? {
                        Some(pair) => Decision::Elementary(pair),
                        None => return Ok(None),
                    },
                }
            };
            let Decision::Elementary((_, c)) = limited else {
                return Ok(None);
            };
            if !k.is_zero(&c) {
                let Some(c) = k.as_rational(&c) else {
                    k.check()?;
                    return Ok(None);
                };
                let gauge = log_derivative::rational_product(
                    k,
                    [self.argument.clone()],
                    std::slice::from_ref(&c),
                )?;
                match gauge {
                    log_derivative::Product::Value(gauge) => {
                        let gauge = self.promote(upper, &gauge)?;
                        let shift = self.promote(upper, &k.multiply(&k.rational(&c), &self.h)?)?;
                        let h = upper.subtract(h, &shift)?;
                        let f = upper.multiply(f, &gauge)?;
                        return match self.exponential(upper, &h, &f)? {
                            Some(Ok(y)) => Ok(Some(Ok(upper.divide(&y, &gauge)?))),
                            other => Ok(other),
                        };
                    }
                    log_derivative::Product::Irrational => {
                        let rate = k.multiply(&k.rational(&c), &self.h)?;
                        let exact = k.subtract(&infinity, &rate)?;
                        let log = shifted::LogRate {
                            argument: &self.argument,
                            scale: c,
                        };
                        let product = match previous {
                            Some(previous) => {
                                log_derivative::shifted_product(previous, k, &exact, &log)?
                            }
                            // At the base a nonzero exact rate is never a
                            // logarithmic derivative, and without one the
                            // power of the argument was just refused.
                            None => log_derivative::Product::Irrational,
                        };
                        match product {
                            log_derivative::Product::Value(inverse) => {
                                // The powers of the current argument and
                                // the earlier factors can be rational as a
                                // product even when neither is rational alone.
                                let inverse = self.promote(upper, &inverse)?;
                                let rate = self.promote(upper, &infinity)?;
                                let h = upper.subtract(h, &rate)?;
                                let f = upper.divide(f, &inverse)?;
                                return match self.exponential(upper, &h, &f)? {
                                    Some(Ok(y)) => Ok(Some(Ok(upper.multiply(&y, &inverse)?))),
                                    other => Ok(other),
                                };
                            }
                            log_derivative::Product::Irrational => lower_log = Some(log),
                            log_derivative::Product::Limit => return Ok(None),
                        }
                    }
                    log_derivative::Product::Limit => return Ok(None),
                }
            } else if !k.is_zero(&infinity)
                && let Some(previous) = previous
            {
                match log_derivative::exact_product(previous, k, &infinity)? {
                    log_derivative::Product::Value(gauge) => {
                        // This exact rate is itself a rational logarithmic
                        // derivative. Replacing y by gauge*y removes the
                        // entire leading rate at primitive infinity.
                        let gauge = self.promote(upper, &gauge)?;
                        let rate = self.promote(upper, &infinity)?;
                        let h = upper.subtract(h, &rate)?;
                        let f = upper.multiply(f, &gauge)?;
                        return match self.exponential(upper, &h, &f)? {
                            Some(Ok(y)) => Ok(Some(Ok(upper.divide(&y, &gauge)?))),
                            other => Ok(other),
                        };
                    }
                    log_derivative::Product::Irrational => {}
                    log_derivative::Product::Limit => return Ok(None),
                }
            }
        }
        let h = hn;
        let (a, divisor) = self.parts(f)?;
        let mut d = divisor.clone();
        if let Some(log) = log {
            let Some(bound) = shifted::normal_bound(self, log, d)? else {
                return Ok(None);
            };
            d = bound;
        }
        let Some(d) = self.special_denominator(&h, &hd, d, log)? else {
            return Ok(None);
        };
        // Use the original denominator when forming f*d^2, then cancel
        // the known divisor exactly. All normal poles of y are cleared by d.
        let target = p::multiply(
            k,
            &a,
            &p::divide_with_remainder(k, &p::multiply(k, &d, &d)?, &divisor)?.0,
        )?;
        let m = p::subtract(
            k,
            &p::multiply(k, &h, &d)?,
            &p::multiply(k, &hd, &self.derive_polynomial(&d)?)?,
        )?;
        let derivative_multiplier = p::multiply(k, &hd, &d)?;
        let target = p::multiply(k, &target, &hd)?;
        if !grows {
            let inherited = if self.exp && self.previous.is_some() {
                log.map(|log| {
                    Ok::<_, Error>((shifted::coefficient(self, log, true)?, log.scale.clone()))
                })
                .transpose()?
            } else {
                shifted_descent
            };
            let from_above = inherited
                .as_ref()
                .map(|(argument, scale)| shifted::LogRate {
                    argument,
                    scale: scale.clone(),
                });
            let Some(solution) = bounded::solve(
                self,
                &derivative_multiplier,
                &m,
                target,
                bounded::Bounds {
                    denominator_degree: d.degree_or_zero(),
                    log,
                    lower_log: lower_log.as_ref().or(from_above.as_ref()),
                },
            )?
            else {
                return Ok(None);
            };
            return Ok(Some(match solution {
                Ok(y) => Ok(upper.divide(&self.at(upper, &y)?, &self.at(upper, &d)?)?),
                Err(degree) => Err(degree),
            }));
        }
        let (y, r) = bounded::growing_column(self, &m, &derivative_multiplier, target)?;
        if let Some(degree) = r.degree() {
            return Ok(Some(Err(degree)));
        }
        Ok(Some(Ok(
            upper.divide(&self.at(upper, &y)?, &self.at(upper, &d)?)?
        )))
    }

    fn special_denominator(
        &self,
        h: &P,
        hd: &P,
        mut d: P,
        log: Option<&shifted::LogRate<'_>>,
    ) -> Result<Option<P>, Error> {
        let k = &self.qx;
        if self.exp && !k.is_zero(&hd.coefficient(k, 0)) {
            let at_zero = k.divide(&h.coefficient(k, 0), &hd.coefficient(k, 0))?;
            // An extra pole at t=0 needs a homogeneous leading
            // coefficient for D + h(0) - n*eta. Specializing at the
            // exponential prime commutes with D on regular functions.
            let supplied_order = d.coefficients().iter().take_while(|c| k.is_zero(c)).count();
            let order = match shifted::resonance(
                self,
                &at_zero,
                -1,
                log,
                supplied_order.saturating_add(1),
            )? {
                log_derivative::Resonance::None => None,
                log_derivative::Resonance::Limit => return Ok(None),
                log_derivative::Resonance::Mode { index, .. } => Some(index),
            };
            if let Some(n) = order {
                let extra = n.saturating_sub(supplied_order);
                if extra != 0 {
                    d = p::multiply(k, &d, &P::monomial(k, k.one(), extra))?;
                }
            }
        }
        Ok(Some(d))
    }

    /// Limited integration under a primitive upper logarithm: f = Dv + c h.
    /// The upper structure test guarantees that h has at least one normal
    /// simple pole at this level, so the ratio of the reduced normal parts
    /// determines the only possible c. The rest must have a rational primitive.
    pub(super) fn limited(
        &self,
        upper: &K<'_, '_>,
        h: &F,
        f: &F,
    ) -> Result<Decision<(F, F)>, Error> {
        if let Some(v) = self.constant_primitive(upper, f)? {
            return Ok(Decision::Elementary((v, upper.zero())));
        }
        let k = &self.qx;
        let (a, d) = self.parts(f)?;
        let Partition { rest, normal, .. } = tower::partition(k, &a, &d, self.exp)?;
        let reduced =
            rational::hermite::differential(k, &rest, &normal, |v| self.derive_polynomial(v))?;
        let simple = p::divide_with_remainder(k, &reduced.remaining, &reduced.squarefree)?.1;
        let (hn, hd) = self.parts(h)?;
        let normal_h = tower::partition(k, &hn, &hd, self.exp)?;
        if !normal_h.principal.is_zero()
            || normal_h.poly.degree_or_zero() != 0
            || normal_h.normal.degree_or_zero() > 1
                && p::gcd(k, &normal_h.normal, &p::derivative(k, &normal_h.normal)?)?
                    .degree_or_zero()
                    != 0
        {
            // A descended rate need not be a logarithmic derivative in
            // the current field: e.g. Dlog(a*exp(u)) = Dlog(a) + Du.
            return Ok(
                match limited::tower(self, upper, std::slice::from_ref(h), f)? {
                    Decision::Elementary((v, mut cs)) => {
                        Decision::Elementary((v, cs.pop().expect("one rate")))
                    }
                    Decision::NonElementary(reason) => Decision::NonElementary(reason),
                    Decision::Unsupported => Decision::Unsupported,
                },
            );
        }
        if normal_h.rest.is_zero() {
            if !simple.is_zero() {
                return Ok(Decision::NonElementary(Obstruction::LimitedNormalResidues));
            }
            let mut modes = tower::partition(k, &a, &d, self.exp)?;
            let (extra, _) = p::divide_with_remainder(k, &reduced.remaining, &reduced.squarefree)?;
            modes.poly = p::add(k, &modes.poly, &extra)?;
            let g = upper.divide(
                &self.at(upper, &reduced.numerator)?,
                &self.at(upper, &reduced.denominator)?,
            )?;
            return match self.integrate_modes(
                upper,
                modes,
                Some(&normal_h.poly.coefficient(k, 0)),
            )? {
                Decision::Elementary((value, c)) => {
                    Ok(Decision::Elementary((upper.add(&g, &value)?, c)))
                }
                Decision::NonElementary(reason) => Ok(Decision::NonElementary(reason)),
                Decision::Unsupported => Ok(Decision::Unsupported),
            };
        }
        let left = p::multiply(k, &simple, &normal_h.normal)?;
        let right = p::multiply(k, &normal_h.rest, &reduced.squarefree)?;
        let c = k.divide(&left.leading_coefficient(k), &right.leading_coefficient(k))?;
        if !k.is_constant(&c) || left != p::scale(k, &right, &c)? {
            return Ok(Decision::NonElementary(Obstruction::LimitedNormalResidues));
        }
        let c = self.promote(upper, &c)?;
        let v = upper.divide(
            &self.at(upper, &reduced.numerator)?,
            &self.at(upper, &reduced.denominator)?,
        )?;
        let f = upper.subtract(
            &upper.subtract(f, &upper.multiply(&c, h)?)?,
            &self.derive(upper, &v)?,
        )?;
        let (a, d) = self.parts(&f)?;
        let components = tower::partition(k, &a, &d, self.exp)?;
        if !components.rest.is_zero() {
            return Ok(Decision::Unsupported);
        }
        match self.primitive_modes(upper, components)? {
            Decision::Elementary(w) => Ok(Decision::Elementary((upper.add(&v, &w)?, c))),
            Decision::NonElementary(reason) => Ok(Decision::NonElementary(reason)),
            Decision::Unsupported => Ok(Decision::Unsupported),
        }
    }

    fn primitive_modes(
        &self,
        upper: &K<'_, '_>,
        partition: Partition,
    ) -> Result<Decision<F>, Error> {
        match self.integrate_modes(upper, partition, None)? {
            Decision::Elementary((value, _)) => Ok(Decision::Elementary(value)),
            Decision::NonElementary(reason) => Ok(Decision::NonElementary(reason)),
            Decision::Unsupported => Ok(Decision::Unsupported),
        }
    }

    fn integrate_modes(
        &self,
        upper: &K<'_, '_>,
        partition: Partition,
        limited: Option<&F>,
    ) -> Result<Decision<(F, F)>, Error> {
        let k = &self.qx;
        let (w, constant) = match self.split_modes(upper, partition)? {
            Decision::Elementary(value) => value,
            other => return Ok(other),
        };
        if k.is_zero(&constant) {
            return Ok(Decision::Elementary((w, upper.zero())));
        }
        if k.is_constant(&constant) {
            let c = self.promote(upper, &constant)?;
            if let Some(v) = self.constant_primitive(upper, &c)? {
                return Ok(Decision::Elementary((upper.add(&w, &v)?, upper.zero())));
            }
        }
        if !self.exp {
            let mut rates = limited.into_iter().cloned().collect::<Vec<_>>();
            rates.push(self.h.clone());
            let (v, mut c) = match limited::descend(self.previous.as_deref(), k, &rates, &constant)?
            {
                Decision::Elementary(value) => value,
                Decision::NonElementary(reason) => return Ok(Decision::NonElementary(reason)),
                Decision::Unsupported => return Ok(Decision::Unsupported),
            };
            let linear = c.pop().expect("rate of the primitive monomial");
            let y = upper.add(
                &self.promote(upper, &v)?,
                &self.at(upper, &P::monomial(k, linear, 1))?,
            )?;
            let c = c.pop().unwrap_or_else(|| k.zero());
            return Ok(Decision::Elementary((
                upper.add(&w, &y)?,
                self.promote(upper, &c)?,
            )));
        }
        let base = if let Some(h) = limited {
            match &self.previous {
                Some(lower) => lower.limited(k, h, &constant)?,
                None => match base::limited(k, h, &constant)? {
                    Some(result) => Decision::Elementary(result),
                    None => Decision::NonElementary(Obstruction::LimitedNormalResidues),
                },
            }
        } else {
            match &self.previous {
                Some(lower) => match lower.primitive(k, &constant)? {
                    Decision::Elementary(value) => Decision::Elementary((value, k.zero())),
                    Decision::NonElementary(reason) => Decision::NonElementary(reason),
                    Decision::Unsupported => Decision::Unsupported,
                },
                None => match base::primitive(k, &constant)? {
                    Some(value) => Decision::Elementary((value, k.zero())),
                    None => Decision::NonElementary(Obstruction::RationalBaseResidues),
                },
            }
        };
        let (base, c) = match base {
            Decision::Elementary(pair) => pair,
            other => return Ok(other),
        };
        Ok(Decision::Elementary((
            upper.add(&w, &self.promote(upper, &base)?)?,
            self.promote(upper, &c)?,
        )))
    }

    /// Reduce nonconstant polynomial and Laurent modes, leaving the
    /// constant right side and the still-free linear primitive term.
    fn split_modes(
        &self,
        upper: &K<'_, '_>,
        partition: Partition,
    ) -> Result<Decision<(F, F)>, Error> {
        let k = &self.qx;
        let Partition {
            poly,
            principal,
            order,
            ..
        } = partition;
        let mut constant = poly.coefficient(k, 0);
        let mut at_special = P::zero();
        let mut at_infinity = P::zero();
        if self.exp {
            for (j, f) in principal
                .coefficients()
                .iter()
                .enumerate()
                .map(|(i, f)| (i as i64 - order as i64, f))
                .chain(
                    poly.coefficients()
                        .iter()
                        .enumerate()
                        .skip(1)
                        .map(|(i, f)| (i as i64, f)),
                )
            {
                if k.is_zero(f) {
                    continue;
                }
                let h = k.multiply(&self.h, &k.integer(j)?)?;
                let equation = match &self.previous {
                    Some(lower) => lower.exponential(k, &h, f)?,
                    None => base::exponential(k, &h, f)?,
                };
                let y = match equation {
                    Some(Ok(value)) => value,
                    Some(Err(degree)) => {
                        return Ok(Decision::NonElementary(Obstruction::ExponentialRde {
                            power: j,
                            degree,
                        }));
                    }
                    None => return Ok(Decision::Unsupported),
                };
                if j < 0 {
                    at_special = p::add(
                        k,
                        &at_special,
                        &P::monomial(k, y, (j + order as i64) as usize),
                    )?;
                } else {
                    at_infinity = p::add(k, &at_infinity, &P::monomial(k, y, j as usize))?;
                }
            }
        } else {
            let mut y = vec![k.zero(); poly.degree_or_zero() + 2];
            for j in (1..=poly.degree_or_zero()).rev() {
                let n = k.integer((j + 1) as i64)?;
                let f = k.subtract(
                    &poly.coefficient(k, j),
                    &k.multiply(&self.h, &k.multiply(&n, &y[j + 1])?)?,
                )?;
                let limited = match &self.previous {
                    Some(lower) => lower.limited(k, &self.h, &f)?,
                    None => match base::limited(k, &self.h, &f)? {
                        Some(value) => Decision::Elementary(value),
                        None => Decision::NonElementary(Obstruction::LimitedLogarithm { power: j }),
                    },
                };
                let (v, c) = match limited {
                    Decision::Elementary(result) => result,
                    other => {
                        return Ok(match other {
                            Decision::NonElementary(reason) => Decision::NonElementary(reason),
                            _ => Decision::Unsupported,
                        });
                    }
                };
                y[j] = v;
                y[j + 1] = k.add(&y[j + 1], &k.divide(&c, &n)?)?;
            }
            constant = k.subtract(&constant, &k.multiply(&self.h, &y[1])?)?;
            at_infinity = P::new(k, y);
        }
        let mut w = self.at(upper, &at_infinity)?;
        if !at_special.is_zero() {
            w = upper.add(
                &w,
                &upper.divide(
                    &self.at(upper, &at_special)?,
                    &self.at(upper, &P::monomial(k, k.one(), order))?,
                )?,
            )?;
        }
        Ok(Decision::Elementary((w, constant)))
    }

    /// Remove normal poles of order greater than one, exposing the exact
    /// linear constraint on a primitive at the simple normal poles.
    fn primitive_normal(&self, upper: &K<'_, '_>, value: &F) -> Result<(F, F), Error> {
        let k = &self.qx;
        let (a, d) = self.parts(value)?;
        let part = tower::partition(k, &a, &d, self.exp)?;
        let r = rational::hermite::differential(k, &part.rest, &part.normal, |v| {
            self.derive_polynomial(v)
        })?;
        let g = upper.divide(
            &self.at(upper, &r.numerator)?,
            &self.at(upper, &r.denominator)?,
        )?;
        let rem = p::divide_with_remainder(k, &r.remaining, &r.squarefree)?.1;
        let residue = upper.divide(&self.at(upper, &rem)?, &self.at(upper, &r.squarefree)?)?;
        Ok((g, residue))
    }

    fn primitive(&self, upper: &K<'_, '_>, value: &F) -> Result<Decision<F>, Error> {
        if let Some(v) = self.constant_primitive(upper, value)? {
            return Ok(Decision::Elementary(v));
        }
        let k = &self.qx;
        let (a, d) = self.parts(value)?;
        let mut partition = tower::partition(k, &a, &d, self.exp)?;
        let reduced =
            rational::hermite::differential(k, &partition.rest, &partition.normal, |v| {
                self.derive_polynomial(v)
            })?;
        let (extra, rem) = p::divide_with_remainder(k, &reduced.remaining, &reduced.squarefree)?;
        if !rem.is_zero() {
            return Ok(Decision::NonElementary(Obstruction::RationalBaseResidues));
        }
        partition.poly = p::add(k, &partition.poly, &extra)?;
        let rational = upper.divide(
            &self.at(upper, &reduced.numerator)?,
            &self.at(upper, &reduced.denominator)?,
        )?;
        match self.primitive_modes(upper, partition)? {
            Decision::Elementary(value) => Ok(Decision::Elementary(upper.add(&rational, &value)?)),
            other => Ok(other),
        }
    }

    fn solve(&self, b: &Builder<'_, '_>, a: &P, d: &P) -> Result<Decision<Expr>, Error> {
        let mut real = b.real;
        for &v in self.parameters.iter().chain(std::iter::once(&self.t)) {
            real &= b
                .ctx
                .facts(v)?
                .domain
                .standard
                .contains(StandardDomain::REALS);
        }
        Tower {
            k: &self.qx,
            b: Builder {
                ctx: b.ctx,
                variable: self.t,
                parameters: self.parameters.clone(),
                real,
            },
            h: self.h.clone(),
            exp: self.exp,
            lower: self.previous.as_deref(),
        }
        .solve(b, a, d)
    }

    pub(super) fn integrate(&self, b: &Builder<'_, '_>, f: &F) -> Result<Decision<Expr>, Error> {
        let (a, d) = self.parts(f)?;
        self.solve(b, &a, &d)
    }

    fn full_parameters(&self) -> Vec<Expr> {
        let mut p = self.parameters.clone();
        p.insert(self.axis, self.t);
        p
    }

    fn normal_degree(&self, p: &P) -> usize {
        let order = if self.exp {
            p.coefficients()
                .iter()
                .take_while(|c| self.qx.is_zero(c))
                .count()
        } else {
            0
        };
        p.degree_or_zero().saturating_sub(order)
    }
}

fn admit<'c, 'w>(
    b: &Builder<'c, 'w>,
    t: Expr,
    argument: Expr,
    exp: bool,
    depth: usize,
) -> Result<Option<Lower<'c, 'w>>, Error> {
    if depth == 16 {
        return Ok(None);
    }
    let ctx = b.ctx;
    let x = b.variable;
    let mut inner = Vec::new();
    collect(ctx, &mut Dependence::new(x), argument, &mut inner)?;
    let (parameters, qx, h, argument) = if inner.is_empty() {
        let qx = K::new(ctx, 1);
        let Some(value) = tower::read(&qx, x, t, t, argument)? else {
            return Ok(None);
        };
        let h = if exp {
            value.du
        } else {
            qx.divide(&value.du, &value.u)?
        };
        (vec![x], qx, h, value.u)
    } else {
        let mut candidate = None;
        for &(lower_t, u, lower_exp) in &inner {
            let Some(lower) = admit(b, lower_t, u, lower_exp, depth + 1)? else {
                continue;
            };
            if let Some(level) = extend_nested(b, (t, argument, exp), &lower)? {
                candidate = Some(level.with_previous(lower));
                break;
            }
        }
        return Ok(candidate);
    };
    let axis = parameters.partition_point(|a| ctx.compare(*a, t).is_lt());
    Ok(Some(Lower {
        qx,
        axis,
        t,
        parameters,
        h,
        argument,
        exp,
        previous: None,
    }))
}

impl<'c, 'w> Lower<'c, 'w> {
    fn with_previous(mut self, lower: Self) -> Self {
        self.previous = Some(Box::new(lower));
        self
    }
}

/// Admit a new nonrational-argument generator over an already admitted
/// coefficient field. Read the argument in that field before applying
/// the structure tests; the argument can involve several generators.
fn extend_nested<'c, 'w>(
    b: &Builder<'c, 'w>,
    (t, argument, exp): (Expr, Expr, bool),
    lower: &Lower<'c, 'w>,
) -> Result<Option<Lower<'c, 'w>>, Error> {
    let ctx = b.ctx;
    let parameters = lower.full_parameters();
    let dep = &mut Dependence::new(t);
    if !reading::parameters(ctx, dep, argument)?
        .is_some_and(|ps| ps.iter().all(|p| parameters.contains(p)))
    {
        return Ok(None);
    }
    let k = K::new(ctx, parameters.len());
    let arg = reading::read(&k, dep, &parameters, argument)?;
    let arg = k.divide(
        &arg.numerator.coefficient(&k, 0),
        &arg.denominator.coefficient(&k, 0),
    )?;
    let differentiated = lower.derive(&k, &arg)?;
    let h = if exp {
        let (n, d) = lower.parts(&differentiated)?;
        // A logarithmic derivative is bounded at infinity and has only
        // simple normal poles, with no pole at the special prime. A pole
        // of a rational derivative is multiple at normal primes.
        if n.degree_or_zero() <= d.degree_or_zero()
            && d.degree_or_zero() == 0
            && log_derivative::in_span(lower, &k, &differentiated)?
        {
            return Ok(None);
        }
        differentiated
    } else {
        let (n, d) = lower.parts(&arg)?;
        let h = k.divide(&differentiated, &arg)?;
        // A normal simple pole of Dlog(arg) excludes a rational primitive.
        // If both normal parts vanish, test the lower modes explicitly.
        if lower.normal_degree(&n) == 0
            && lower.normal_degree(&d) == 0
            && !matches!(lower.primitive(&k, &h)?, Decision::NonElementary(_))
        {
            return Ok(None);
        }
        h
    };
    let axis = parameters.partition_point(|a| ctx.compare(*a, t).is_lt());
    Ok(Some(Lower {
        qx: k,
        axis,
        t,
        parameters,
        h,
        argument: arg,
        exp,
        previous: None,
    }))
}

/// Build a topological ordering from all generator occurrences, not just
/// one chain of nested arguments. The rational-argument levels are
/// ordered first, after checking their independence together.
fn admit_branching<'c, 'w>(
    b: &Builder<'c, 'w>,
    heads: &[(Expr, Expr, bool)],
) -> Result<Option<Lower<'c, 'w>>, Error> {
    let mut pending = heads.to_vec();
    let mut base = vec![];
    let mut composed = vec![];
    let dep = &mut Dependence::new(b.variable);
    let mut seen = std::collections::HashSet::new();
    while let Some(head) = pending.pop() {
        if !seen.insert(head.0) {
            continue;
        }
        if seen.len() > 16 {
            return Ok(None);
        }
        let mut inner = vec![];
        collect(b.ctx, dep, head.1, &mut inner)?;
        if inner.is_empty() {
            base.push(head);
        } else {
            composed.push(head);
            pending.extend(inner);
        }
    }
    if base.is_empty() || composed.is_empty() {
        return Ok(None);
    }
    base.sort_by(|a, b_head| b.ctx.compare(a.0, b_head.0));
    composed.sort_by(|a, b_head| b.ctx.compare(a.0, b_head.0));
    let Some(mut lower) = independent::admit(b, &base)? else {
        return Ok(None);
    };
    while !composed.is_empty() {
        let mut next = None;
        for (i, head) in composed.iter().copied().enumerate() {
            if let Some(level) = extend_nested(b, head, &lower)? {
                next = Some((i, level));
                break;
            }
        }
        let Some((i, level)) = next else {
            return Ok(None);
        };
        composed.remove(i);
        lower = level.with_previous(lower);
    }
    Ok(Some(lower))
}

fn solve_in(b: &Builder<'_, '_>, level: Lower<'_, '_>, e: Expr) -> Result<Decision<Expr>, Error> {
    let ctx = b.ctx;
    let dep = &mut Dependence::new(level.t);
    if !reading::parameters(ctx, dep, e)?
        .is_some_and(|ps| ps.iter().all(|p| level.parameters.contains(p)))
    {
        return Ok(Decision::Unsupported);
    }
    let f = reading::read(&level.qx, dep, &level.parameters, e)?;
    if f.denominator.is_zero() {
        return Ok(Decision::Unsupported);
    }
    level.solve(b, &f.numerator, &f.denominator)
}

pub(super) fn decide(
    b: &Builder<'_, '_>,
    e: Expr,
    heads: &[(Expr, Expr, bool)],
) -> Result<Decision<Expr>, Error> {
    decide_with_log_factors(b, e, heads, true)
}

fn decide_with_log_factors(
    b: &Builder<'_, '_>,
    e: Expr,
    heads: &[(Expr, Expr, bool)],
    normalize_log_factors: bool,
) -> Result<Decision<Expr>, Error> {
    // Larger sums are better left to ordinary integration by linearity.
    // No candidate order here can adjoin more than sixteen generators.
    if heads.len() > 16 {
        return Ok(Decision::Unsupported);
    }
    let mut composed = [0; 2];
    for &(top, argument, exp) in heads {
        let mut inner = Vec::new();
        collect(
            b.ctx,
            &mut Dependence::new(b.variable),
            argument,
            &mut inner,
        )?;
        if !inner.is_empty() {
            composed[usize::from(exp)] += 1;
        }
        if !inner.is_empty()
            && let Some(level) = admit(b, top, argument, exp, 0)?
        {
            let result = solve_in(b, level, e)?;
            if !matches!(result, Decision::Unsupported) {
                return Ok(result);
            }
        }
    }
    if let Some(level) = independent::admit(b, heads)? {
        return solve_in(b, level, e);
    }
    if let Some((reduced, generators)) = coordinates::normalize(b, e, heads)? {
        if let [(t, u, exp)] = generators.as_slice() {
            return tower::decide(b, reduced, *t, *u, *exp);
        }
        if let Some(level) = independent::admit(b, &generators)? {
            return solve_in(b, level, reduced);
        }
    }
    if let Some(level) = admit_branching(b, heads)? {
        let result = solve_in(b, level, e)?;
        if !matches!(result, Decision::Unsupported) {
            return Ok(result);
        }
    }
    let exponentials = if composed[1] > 1 {
        coordinates::normalize_composed(b, e, heads, true)?
    } else {
        None
    };
    let reduced = match exponentials {
        Some(reduced) => Some(reduced),
        None => {
            let base = coordinates::normalize_logarithms(b, e, heads)?;
            if base.is_some() || composed[0] < 2 {
                base
            } else {
                coordinates::normalize_composed(b, e, heads, false)?
            }
        }
    };
    if let Some(reduced) = reduced {
        let mut generators = Vec::new();
        let mut dep = Dependence::new(b.variable);
        collect(b.ctx, &mut dep, reduced, &mut generators)?;
        if let [(t, u, exp)] = generators.as_slice() {
            let result = tower::decide(b, reduced, *t, *u, *exp)?;
            if !matches!(result, Decision::Unsupported) {
                return Ok(result);
            }
        }
        if generators.len() < heads.len() && !generators.is_empty() {
            return decide_with_log_factors(b, reduced, &generators, normalize_log_factors);
        }
    }
    if normalize_log_factors
        && composed[1] > 0
        && let Some(reduced) = coordinates::normalize_positive_log_factors(b, e, heads)?
        && reduced != e
    {
        let mut generators = Vec::new();
        collect(
            b.ctx,
            &mut Dependence::new(b.variable),
            reduced,
            &mut generators,
        )?;
        if generators.is_empty() {
            if let Some(v) = change::rational_at(b, b.variable, reduced, b.variable, b.real)? {
                return Ok(Decision::Elementary(v));
            }
        } else if let [(t, u, exp)] = generators.as_slice() {
            let result = tower::decide(b, reduced, *t, *u, *exp)?;
            if !matches!(result, Decision::Unsupported) {
                return Ok(result);
            }
        }
        return decide_with_log_factors(b, reduced, &generators, false);
    }
    Ok(Decision::Unsupported)
}
