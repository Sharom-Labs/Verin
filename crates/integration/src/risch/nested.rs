//! The lower differential field of a two-generator tower. Both generators
//! must pass a no-new-constants test before the upper reduction can prove
//! anything. Expressing a generator as a symbolic subterm is not such a test.
use super::*;
use crate::build::Expressible;
use crate::polynomial::Pair;
use tower::{Decision, Obstruction, Partition, Tower};
use verin_kernel::StandardDomain;
use verin_polynomials::{Monomial, MultivariateIntegerPolynomial as Multi};

pub(super) struct Lower<'c, 'w> {
    qx: K<'c, 'w>,
    x_index: usize,
    t: Expr,
    u: Expr,
    h: F,
    exp: bool,
}

impl Lower<'_, '_> {
    fn coefficients(&self, poly: &Multi) -> Result<P, Error> {
        let mut groups = Vec::<Vec<_>>::new();
        for (m, c) in poly.terms() {
            let powers = m.exponents();
            let j = powers[1 - self.x_index] as usize;
            if groups.len() <= j {
                groups.resize_with(j + 1, Vec::new);
            }
            groups[j].push((Monomial::new(vec![powers[self.x_index]]), c.clone()));
        }
        let k = &self.qx;
        let one = k.one();
        let cs = groups
            .into_iter()
            .map(|terms| {
                let numerator =
                    Multi::new(1, poly.order(), terms).map_err(crate::polynomial_error)?;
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
                    let mut powers = vec![0; 2];
                    powers[self.x_index] = m.exponents()[0];
                    (Monomial::new(powers), c.clone())
                })
                .collect();
            Multi::new(2, poly.order(), terms).map_err(crate::polynomial_error)
        };
        k.polynomial_fraction(
            polynomial(&value.numerator)?,
            polynomial(&value.denominator)?,
        )
    }

    fn at(&self, k: &K<'_, '_>, polynomial: &P) -> Result<F, Error> {
        let t = k.parameter(1 - self.x_index)?;
        let mut value = k.zero();
        for c in polynomial.coefficients().iter().rev() {
            value = k.add(&k.multiply(&value, &t)?, &self.promote(k, c)?)?;
        }
        Ok(value)
    }

    fn dt(&self, k: &K<'_, '_>) -> Result<F, Error> {
        let h = self.promote(k, &self.h)?;
        if self.exp {
            k.multiply(&h, &k.parameter(1 - self.x_index)?)
        } else {
            Ok(h)
        }
    }

    pub(super) fn derive(&self, k: &K<'_, '_>, value: &F) -> Result<F, Error> {
        k.add(
            &base::partial(k, value, self.x_index)?,
            &k.multiply(&self.dt(k)?, &base::partial(k, value, 1 - self.x_index)?)?,
        )
    }

    fn derive_polynomial(&self, poly: &P) -> Result<P, Error> {
        let k = &self.qx;
        let d = p::map(k, k, poly, |c| base::derive(k, c))?;
        let dt = P::monomial(k, self.h.clone(), usize::from(self.exp));
        p::add(k, &d, &p::multiply(k, &dt, &p::derivative(k, poly)?)?)
    }

    /// For a polynomial h = j D(u) of positive degree in the lower
    /// monomial, the cleared RDE has an image whose degree strictly
    /// increases. The only extra denominator bound needed is at the
    /// lower exponential's special prime t=0 (a possible homogeneous mode).
    pub(super) fn exponential(
        &self,
        upper: &K<'_, '_>,
        h: &F,
        f: &F,
    ) -> Result<Option<Result<F, usize>>, Error> {
        let k = &self.qx;
        let (h, hd) = self.parts(h)?;
        if hd.degree() != Some(0) || h.degree_or_zero() == 0 {
            return Ok(None);
        }
        let (a, divisor) = self.parts(f)?;
        let mut d = divisor.clone();
        if self.exp {
            let at_zero = h.coefficient(k, 0);
            let resonance = k.divide(&at_zero, &self.h)?;
            // A pole of order n beyond the poles of f would require a
            // rational solution to D(c)+[h(0)-n eta]c=0. The bracket is
            // the derivative of a rational function, so it must be zero.
            if k.is_constant(&resonance) {
                let Some(resonance) = k.as_rational(&resonance) else {
                    k.check()?;
                    return Ok(None);
                };
                if resonance.is_integer() && !resonance.numerator().is_negative() {
                    let Some(n) = resonance.numerator().to_i64().filter(|n| *n <= 128) else {
                        return Ok(None);
                    };
                    let order = d.coefficients().iter().take_while(|c| k.is_zero(c)).count();
                    let extra = (n as usize).saturating_sub(order);
                    if extra != 0 {
                        d = p::multiply(k, &d, &P::monomial(k, k.one(), extra))?;
                    }
                }
            }
        }
        // Use the original denominator when forming f*d^2, then cancel
        // the known divisor exactly. All normal poles of y are cleared by d.
        let target = p::multiply(
            k,
            &a,
            &p::divide_with_remainder(k, &p::multiply(k, &d, &d)?, &divisor)?.0,
        )?;
        let m = p::subtract(k, &p::multiply(k, &h, &d)?, &self.derive_polynomial(&d)?)?;
        let mut r = target;
        let mut y = P::zero();
        while let Some(j) = r.degree().and_then(|n| n.checked_sub(m.degree_or_zero())) {
            k.check()?;
            let q = P::monomial(
                k,
                k.divide(&r.leading_coefficient(k), &m.leading_coefficient(k))?,
                j,
            );
            let image = p::add(
                k,
                &p::multiply(k, &m, &q)?,
                &p::multiply(k, &d, &self.derive_polynomial(&q)?)?,
            )?;
            r = p::subtract(k, &r, &image)?;
            y = p::add(k, &y, &q)?;
        }
        if let Some(degree) = r.degree() {
            return Ok(Some(Err(degree)));
        }
        Ok(Some(Ok(
            upper.divide(&self.at(upper, &y)?, &self.at(upper, &d)?)?
        )))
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
        let k = &self.qx;
        let (a, d) = self.parts(f)?;
        let Partition { rest, normal, .. } = tower::partition(k, &a, &d, self.exp)?;
        if normal.degree_or_zero() > 12 {
            return Ok(Decision::Unsupported);
        }
        let reduced =
            rational::hermite::differential(k, &rest, &normal, |v| self.derive_polynomial(v))?;
        let simple = p::divide_with_remainder(k, &reduced.remaining, &reduced.squarefree)?.1;
        let (n, d) = self.parts(h)?;
        let normal_h = tower::partition(k, &n, &d, self.exp)?;
        if normal_h.rest.is_zero() {
            return Ok(Decision::Unsupported);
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
                let y = match base::exponential(k, &h, f)? {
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
                let Some((v, c)) = base::limited(k, &self.h, &f)? else {
                    return Ok(Decision::NonElementary(Obstruction::LimitedLogarithm {
                        power: j,
                    }));
                };
                y[j] = v;
                y[j + 1] = k.add(&y[j + 1], &k.divide(&c, &n)?)?;
            }
            constant = k.subtract(&constant, &k.multiply(&self.h, &y[1])?)?;
            at_infinity = P::new(k, y);
        }
        let Some(base) = base::primitive(k, &constant)? else {
            return Ok(Decision::NonElementary(Obstruction::RationalBaseResidues));
        };
        let mut w = upper.add(&self.promote(upper, &base)?, &self.at(upper, &at_infinity)?)?;
        if !at_special.is_zero() {
            w = upper.add(
                &w,
                &upper.divide(
                    &self.at(upper, &at_special)?,
                    &self.at(upper, &P::monomial(k, k.one(), order))?,
                )?,
            )?;
        }
        Ok(Decision::Elementary(w))
    }

    pub(super) fn integrate(
        &self,
        k: &K<'_, '_>,
        upper: &Builder<'_, '_>,
        b: &Builder<'_, '_>,
        f: &F,
    ) -> Result<Decision<Expr>, Error> {
        let e = k.expression(upper, f)?;
        let e = match b.ctx.view(e)? {
            NodeView::Guarded { value, .. } => value,
            _ => e,
        };
        if !Dependence::new(self.t).mentions(b.ctx, e)? {
            let k = &self.qx;
            let dep = Dependence::new(self.t);
            let fraction = reading::read(k, &dep, &[b.variable], e)?;
            let a = k.divide(
                &fraction.numerator.coefficient(k, 0),
                &fraction.denominator.coefficient(k, 0),
            )?;
            return Ok(match base::integrate(b, &a)? {
                Some(y) => Decision::Elementary(y),
                None => Decision::Unsupported,
            });
        }
        tower::decide(b, e, self.t, self.u, self.exp)
    }
}

pub(super) fn decide(
    b: &Builder<'_, '_>,
    e: Expr,
    heads: &[(Expr, Expr, bool)],
) -> Result<Decision<Expr>, Error> {
    let ctx = b.ctx;
    let x = b.variable;
    for &(top, argument, exp) in heads {
        let mut inner = Vec::new();
        collect(ctx, &mut Dependence::new(x), argument, &mut inner)?;
        let &[(t, u, inner_exp)] = inner.as_slice() else {
            continue;
        };
        let qx = K::new(ctx, 1);
        let Some(lower) = tower::read(&qx, x, t, t, u)? else {
            continue;
        };
        let h = if inner_exp {
            lower.du
        } else {
            qx.divide(&lower.du, &lower.u)?
        };
        let mut parameters = vec![x, t];
        parameters.sort_by(|a, b| ctx.compare(*a, *b));
        let lower = Lower {
            qx,
            x_index: usize::from(parameters[0] != x),
            t,
            u,
            h,
            exp: inner_exp,
        };
        let dep = &mut Dependence::new(top);
        let readable = |ps: Vec<Expr>| ps.iter().all(|p| parameters.contains(p));
        if !reading::parameters(ctx, dep, e)?.is_some_and(readable)
            || !reading::parameters(ctx, dep, argument)?.is_some_and(readable)
        {
            continue;
        }
        let k = &K::new(ctx, 2);
        let arg = reading::read(k, dep, &parameters, argument)?;
        let arg = k.divide(
            &arg.numerator.coefficient(k, 0),
            &arg.denominator.coefficient(k, 0),
        )?;
        let (n, d) = lower.parts(&arg)?;
        let normal_degree = |p: &P| {
            let order = if inner_exp {
                p.coefficients()
                    .iter()
                    .take_while(|c| lower.qx.is_zero(c))
                    .count()
            } else {
                0
            };
            p.degree_or_zero().saturating_sub(order)
        };
        let h = if exp {
            // A nonconstant polynomial in t retains its positive degree
            // after D. For an exp lower monomial the leading coefficient
            // would otherwise violate its no-new-constants test. Log
            // derivatives are bounded at t=infinity in either case.
            if d.degree() != Some(0) || n.degree_or_zero() == 0 {
                continue;
            }
            let h = lower.derive(k, &arg)?;
            // For a primitive lower monomial a constant leading
            // coefficient can lose degree on differentiation.
            if lower.parts(&h)?.0.degree_or_zero() == 0 {
                continue;
            }
            h
        } else {
            // D(arg)/arg has a normal simple pole, impossible for an
            // exact derivative of a rational element of the lower field.
            if normal_degree(&n) == 0 && normal_degree(&d) == 0 {
                continue;
            }
            k.divide(&lower.derive(k, &arg)?, &arg)?
        };
        let f = reading::read(k, dep, &parameters, e)?;
        if f.denominator.is_zero() {
            continue;
        }
        let real = b.real
            && ctx
                .facts(t)?
                .domain
                .standard
                .contains(StandardDomain::REALS)
            && ctx
                .facts(top)?
                .domain
                .standard
                .contains(StandardDomain::REALS);
        let tower = Tower {
            k,
            b: Builder {
                ctx,
                variable: top,
                parameters,
                real,
            },
            h,
            exp,
            lower: Some(&lower),
        };
        return tower.solve(b, &f.numerator, &f.denominator);
    }
    Ok(Decision::Unsupported)
}
