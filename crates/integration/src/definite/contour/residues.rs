//! Local Laurent coefficients in Q(α), before inserting the contour weight.
use super::*;
use crate::{field::ExtensionField, rational::Factoring};
use verin_polynomials::{RationalPolynomial, RootLocation};

pub(super) struct Contour<'a, 'c, 'w> {
    pub b: &'a Builder<'c, 'w>,
    pub k: &'a RationalField<'c, 'w>,
    pub i: Expr,
    pub pi: Expr,
}

pub(super) struct Wave {
    pub mode: B,
    pub omega: Expr,
    pub phase: Expr,
    pub root: Option<Rational>,
}

impl Contour<'_, '_, '_> {
    pub(super) fn semicircle(
        &self,
        a: &Q,
        d: &Q,
        wave: Option<&Wave>,
    ) -> Result<Option<Expr>, Error> {
        let b = self.b;
        let i_pi = b.multiply(&[self.i, self.pi])?;
        let mut values = Vec::new();
        let complete = self.each_pole(a, d, |location, root, jet, _| {
            let (multiplier, boundary_value) = match location {
                RootLocation::Complex(z) if z.imaginary_lower.signum() >= 0 => {
                    (b.integer(2)?, None)
                }
                RootLocation::Complex(_) => return Ok(true),
                RootLocation::Real(_) => {
                    // The projected real integrand must be regular at the
                    // pole. The auxiliary exponential contour still has a
                    // simple pole there and picks up half its residue.
                    let Some(w) = wave.filter(|_| jet.len() == 1) else {
                        return Ok(false);
                    };
                    let Some(at) = self.removable_wave_value(w, root)? else {
                        return Ok(false);
                    };
                    (b.integer(1)?, Some(at))
                }
            };
            let weight = if let Some(w) = wave {
                let c = b.multiply(&[self.i, w.omega])?;
                let at = if let Some(value) = boundary_value {
                    value
                } else {
                    let arg = b.add(&[b.multiply(&[c, root])?, b.multiply(&[self.i, w.phase])?])?;
                    b.ctx.construct_builtin(B::Exp, &[arg])?
                };
                exp_jet(b, c, at, jet.len())?
            } else {
                vec![b.integer(1)?]
            };
            values.push(b.multiply(&[multiplier, i_pi, self.residue(root, jet, &weight)?])?);
            Ok(true)
        })?;
        if !complete {
            return Ok(None);
        }
        let value = b.add(&values)?;
        if let Some(w) = wave {
            match w.mode {
                B::Sin => b.function("imaginary_part", value).map(Some),
                B::Exp => Ok(Some(value)),
                _ => b.function("real_part", value).map(Some),
            }
        } else {
            b.function("real_part", value).map(Some)
        }
    }

    fn removable_wave_value(&self, wave: &Wave, pole: Expr) -> Result<Option<Expr>, Error> {
        let b = self.b;
        let (complement, scale) = match wave.mode {
            B::Sin => (B::Cos, b.integer(1)?),
            B::Cos => (B::Sin, self.i),
            _ => return Ok(None),
        };
        if let Some(root) = &wave.root
            && super::super::path::rational(b.ctx, pole)?.as_ref() == Some(root)
        {
            return Ok(Some(scale));
        }
        let phase = b.add(&[b.multiply(&[wave.omega, pole])?, wave.phase])?;
        // Exactly ±1 for the complementary projection proves that the
        // requested projection vanishes; interval estimates do not suffice.
        let value = b.ctx.construct_builtin(complement, &[phase])?;
        if value == b.integer(1)? || value == b.integer(-1)? {
            return b.multiply(&[value, scale]).map(Some);
        }
        Ok(None)
    }

    /// A nonreal conjugate pair of roots of the log argument contributes
    /// twice the real part of Log(z-r), choosing its lower root r. A real
    /// root contributes once. All of these logarithms are analytic in
    /// the upper half-plane, with at most logarithmic boundary points.
    pub(super) fn logarithmic_semicircle(
        &self,
        a: &Q,
        d: &Q,
        [u, v]: [&Q; 2],
        absolute: bool,
    ) -> Result<Option<Expr>, Error> {
        let k = self.k;
        let b = self.b;
        let scale = k.divide(&u.leading_coefficient(k), &v.leading_coefficient(k))?;
        let constant = b.logarithm(b.rational(&scale.abs())?, false)?;
        let mut factors = Vec::new();
        let mut odd = Q::constant(k, k.one());
        for (poly, sign) in [(u, 1_i64), (v, -1)] {
            for (j, squarefree) in p::square_free(k, poly)?.into_iter().enumerate() {
                for factor in k.irreducible_factors(&squarefree)? {
                    let mut real = false;
                    let Some(_) = self.each_root(&factor, |location, root| {
                        let multiplicity = match location {
                            RootLocation::Real(_) => {
                                real = true;
                                1
                            }
                            RootLocation::Complex(z) if z.imaginary_upper.signum() <= 0 => 2,
                            _ => return Ok(true),
                        };
                        factors.push((root, sign * multiplicity * (j as i64 + 1)));
                        Ok(true)
                    })?
                    else {
                        return Ok(None);
                    };
                    if !absolute && real && j % 2 == 0 {
                        odd = p::multiply(k, &odd, &factor)?;
                    }
                }
            }
        }
        let mut negative = scale.signum() < 0;
        // Im Log(x-r+i0) is pi to the left of r and zero to the
        // right. The negative-sign indicator changes only at odd-order
        // real roots/poles; encode those jumps in a second analytic weight.
        let start = if !absolute && negative {
            b.multiply(&[self.i, self.pi])?
        } else {
            b.integer(0)?
        };
        let mut phase = Vec::new();
        if odd.degree_or_zero() != 0 {
            let Some(root_fn) = b.ctx.registry().function("root") else {
                return Ok(None);
            };
            let (_, integer) = RationalPolynomial::new(odd.coefficients().to_vec())
                .content_and_primitive_part(k.ctx.run())
                .map_err(crate::polynomial_error)?;
            let count = integer
                .isolate_real_roots(k.ctx.run())
                .map_err(crate::polynomial_error)?
                .len();
            let poly = b
                .ctx
                .lambda(1, build::polynomial(k, b, &odd, b.ctx.slot(0)?)?)?;
            for j in (0..count).rev() {
                let root = b.ctx.construct(root_fn, &[poly, b.integer(j as i64)?])?;
                phase.push((root, if negative { -1 } else { 1 }));
                negative = !negative;
            }
        }
        let phase_needed = !phase.is_empty() || !absolute && scale.signum() < 0;
        let mut values = Vec::new();
        let mut arguments = Vec::new();
        let mut boundary_values = Vec::new();
        let mut boundary_arguments = Vec::new();
        if !self.each_pole(a, d, |location, root, jet, factor| {
            let boundary = match location {
                RootLocation::Real(_) => {
                    // For a reduced argument u/v, Log(u/v) vanishes at
                    // u=v to the same order as u-v; Log|u/v| can also
                    // vanish at u=-v. Check through the full pole order.
                    let modulus = p::power(k, factor, jet.len() as u32)?;
                    let divisible = |candidate| -> Result<bool, Error> {
                        Ok(p::divide_with_remainder(k, &candidate, &modulus)?
                            .1
                            .is_zero())
                    };
                    if !divisible(p::subtract(k, u, v)?)?
                        && !(absolute && divisible(p::add(k, u, v)?)?)
                    {
                        return Ok(false);
                    }
                    true
                }
                RootLocation::Complex(z) if z.imaginary_lower.signum() >= 0 => false,
                _ => return Ok(true),
            };
            // For an indent at a removable pole, the projected principal
            // part is zero. Powers of (z-root)^{-1} above the first integrate
            // to primitives with zero projection at the real endpoints;
            // only the clockwise semicircle's simple-residue term remains.
            let append = |values: &mut Vec<_>, constant, factors| -> Result<(), Error> {
                let weight = self.logarithm_jet(root, jet.len(), constant, factors)?;
                values.push(self.residue(root, jet, &weight)?);
                Ok(())
            };
            append(
                if boundary {
                    &mut boundary_values
                } else {
                    &mut values
                },
                constant,
                &factors,
            )?;
            if phase_needed {
                append(
                    if boundary {
                        &mut boundary_arguments
                    } else {
                        &mut arguments
                    },
                    start,
                    &phase,
                )?;
            }
            Ok(true)
        })? {
            return Ok(None);
        }
        let scale = b.multiply(&[b.integer(2)?, self.pi, self.i])?;
        let sum = |terms: &[Expr], boundary: &[Expr]| {
            let interior = b.multiply(&[scale, b.add(terms)?])?;
            if boundary.is_empty() {
                return Ok(interior);
            }
            b.add(&[interior, b.multiply(&[self.pi, self.i, b.add(boundary)?])?])
        };
        let real = b.function("real_part", sum(&values, &boundary_values)?)?;
        if !phase_needed {
            return Ok(Some(real));
        }
        let imaginary = b.function("imaginary_part", sum(&arguments, &boundary_arguments)?)?;
        b.add(&[real, b.multiply(&[self.i, imaginary])?]).map(Some)
    }

    fn logarithm_jet(
        &self,
        root: Expr,
        len: usize,
        constant: Expr,
        factors: &[(Expr, i64)],
    ) -> Result<Vec<Expr>, Error> {
        let b = self.b;
        let mut weight = vec![b.integer(0)?; len];
        weight[0] = constant;
        for &(branch, n) in factors {
            let difference = b.add(&[root, b.multiply(&[b.integer(-1)?, branch])?])?;
            weight[0] = b.add(&[
                weight[0],
                b.multiply(&[b.integer(n)?, b.logarithm(difference, false)?])?,
            ])?;
            let inverse = b.divide(b.integer(-1)?, difference)?;
            let mut coefficient = b.integer(-n)?;
            for (j, term) in weight.iter_mut().enumerate().skip(1) {
                coefficient = b.multiply(&[coefficient, inverse])?;
                *term = b.add(&[*term, b.divide(coefficient, b.integer(j as i64)?)?])?;
            }
        }
        Ok(weight)
    }

    /// Keep the rational denominator in its original coordinate. The
    /// ray with origin c and direction s uses Log(-s(z-c)); substitution
    /// y=s(z-c) multiplies every residue of the weighted function by s.
    /// Every real pole must lie strictly off the closed ray.
    pub(super) fn rational_ray(
        &self,
        a: &Q,
        d: &Q,
        origin: Expr,
        direction: i64,
    ) -> Result<Option<Expr>, Error> {
        let b = self.b;
        let relation = if direction > 0 { B::Less } else { B::Greater };
        let sign = b.integer(-direction)?;
        let reflected_origin = b.multiply(&[b.integer(direction)?, origin])?;
        let mut values = Vec::new();
        let complete = self.each_pole(a, d, |location, root, jet, _| {
            if matches!(location, RootLocation::Real(_))
                && !super::super::path::proved(b.ctx, relation, root, origin)?
            {
                return Ok(false);
            }
            let arg = b.add(&[b.multiply(&[sign, root])?, reflected_origin])?;
            let mut weight = vec![b.logarithm(arg, false)?];
            if jet.len() > 1 {
                let ratio = b.divide(b.integer(direction)?, arg)?;
                let mut coefficient = b.integer(-1)?;
                for j in 1..jet.len() {
                    coefficient = b.multiply(&[coefficient, ratio])?;
                    weight.push(b.divide(coefficient, b.integer(j as i64)?)?);
                }
            }
            values.push(self.residue(root, jet, &weight)?);
            Ok(true)
        })?;
        if !complete {
            return Ok(None);
        }
        b.multiply(&[sign, b.function("real_part", b.add(&values)?)?])
            .map(Some)
    }

    pub(super) fn keyhole(
        &self,
        a: &Q,
        d: &Q,
        log_power: usize,
        shift: Expr,
        removable: Option<(&Rational, i64)>,
    ) -> Result<Option<Expr>, Error> {
        let b = self.b;
        let mut residues = vec![Vec::new(); log_power + 1];
        let complete = self.each_pole(a, d, |location, root, jet, factor| {
            let on_cut = matches!(location, RootLocation::Real(r)
                if r.upper.signum() > 0 || r.is_exact() && r.upper.is_zero());
            let log_at_root = if on_cut {
                // Detour around a pole only if the requested logarithm
                // vanishes to sufficient order there. In the polynomial
                // combination of logarithmic moments the bank germs have
                // identical principal parts. Their two clockwise detours
                // then contribute one negative residue, equivalently the
                // average of the bank residues before recombining moments.
                let Some((scale, degree)) = removable.filter(|_| jet.len() <= log_power) else {
                    return Ok(false);
                };
                // The positive root of |scale| x^degree = 1 is
                // simple and can be algebraic. Membership is an exact
                // polynomial divisibility test in the local pole field.
                let k = self.k;
                let value = if degree > 0 {
                    k.inverse(&scale.abs())?
                } else {
                    scale.abs()
                };
                let zeroes = p::subtract(
                    k,
                    &Q::monomial(k, k.one(), degree.unsigned_abs() as usize),
                    &Q::constant(k, value),
                )?;
                if !p::divide_with_remainder(k, &zeroes, factor)?.1.is_zero() {
                    return Ok(false);
                }
                b.add(&[
                    b.multiply(&[b.integer(-1)?, shift])?,
                    b.multiply(&[self.i, self.pi])?,
                ])?
            } else {
                b.logarithm(b.multiply(&[b.integer(-1)?, root])?, false)?
            };
            let mut logarithm = vec![log_at_root];
            let inverse = b.divide(b.integer(-1)?, root)?;
            let mut power = b.integer(-1)?;
            for n in 1..jet.len() {
                power = b.multiply(&[power, inverse])?;
                logarithm.push(b.divide(power, b.integer(n as i64)?)?);
            }
            let mut weight = logarithm.clone();
            for (n, values) in residues.iter_mut().enumerate() {
                values.push(self.residue(root, jet, &weight)?);
                if n < log_power {
                    let mut next = Vec::with_capacity(weight.len());
                    for j in 0..weight.len() {
                        let terms = (0..=j)
                            .map(|i| b.multiply(&[weight[i], logarithm[j - i]]))
                            .collect::<Result<Vec<_>, _>>()?;
                        next.push(b.add(&terms)?);
                    }
                    weight = next;
                }
            }
            Ok(true)
        })?;
        if !complete {
            return Ok(None);
        }
        // The two banks carry log(x) ∓ iπ. Divide their difference by
        // -2πi: for the (n+1)st power the leading term is (n+1) log^n(x)
        // and the lower terms involve only the earlier moments.
        let mut moments = Vec::new();
        for (n, entries) in residues.into_iter().enumerate() {
            let m = (n + 1) as i64;
            let sum = b.function("real_part", b.add(&entries)?)?;
            let mut terms = vec![b.multiply(&[b.integer(-1)?, sum])?];
            let mut binomial = 1;
            for j in 1..=m {
                binomial = binomial * (m + 1 - j) / j;
                if j >= 3 && j % 2 == 1 {
                    let sign = if j % 4 == 3 { 1 } else { -1 };
                    terms.push(b.multiply(&[
                        b.integer(sign * binomial)?,
                        b.ctx.power(self.pi, b.integer(j - 1)?)?,
                        moments[(m - j) as usize],
                    ])?);
                }
            }
            moments.push(b.divide(b.add(&terms)?, b.integer(m)?)?);
        }
        if shift == b.integer(0)? || log_power == 0 {
            return Ok(moments.pop());
        }
        // Apply the real dilation and, on the negative bank of the
        // original principal log, the +iπ branch value.
        let mut binomial = 1;
        let n = log_power as i64;
        let mut terms = Vec::with_capacity(moments.len());
        for (j, moment) in moments.into_iter().enumerate() {
            let j = j as i64;
            terms.push(b.multiply(&[
                b.integer(binomial)?,
                b.ctx.power(shift, b.integer(n - j)?)?,
                moment,
            ])?);
            binomial = binomial * (n - j) / (j + 1);
        }
        b.add(&terms).map(Some)
    }

    fn residue(&self, root: Expr, jet: &[Q], weight: &[Expr]) -> Result<Expr, Error> {
        let mut terms = Vec::new();
        for (c, w) in jet.iter().rev().zip(weight) {
            if !c.is_zero() {
                terms.push(
                    self.b
                        .multiply(&[build::polynomial(self.k, self.b, c, root)?, *w])?,
                );
            }
        }
        self.b.add(&terms)
    }

    fn each_pole(
        &self,
        a: &Q,
        d: &Q,
        mut visit: impl FnMut(RootLocation, Expr, &[Q], &Q) -> Result<bool, Error>,
    ) -> Result<bool, Error> {
        let k = self.k;
        for (order, squarefree) in p::square_free(k, d)?.into_iter().enumerate() {
            let m = order + 1;
            for s in k.irreducible_factors(&squarefree)? {
                k.check()?;
                let mut jet = None;
                let Some(complete) = self.each_root(&s, |location, root| {
                    let coefficients = match &jet {
                        Some(coefficients) => coefficients,
                        None => jet.insert(local(k, a, d, &s, m)?),
                    };
                    visit(location, root, coefficients, &s)
                })?
                else {
                    return Ok(false);
                };
                if !complete {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn each_root(
        &self,
        s: &Q,
        mut visit: impl FnMut(RootLocation, Expr) -> Result<bool, Error>,
    ) -> Result<Option<bool>, Error> {
        let k = self.k;
        let b = self.b;
        let Some(root_fn) = b.ctx.registry().function("root") else {
            return Ok(None);
        };
        let (_, integer) = RationalPolynomial::new(s.coefficients().to_vec())
            .content_and_primitive_part(k.ctx.run())
            .map_err(crate::polynomial_error)?;
        let boxes = integer
            .isolate_roots(k.ctx.run())
            .map_err(crate::polynomial_error)?;
        let slot = b.ctx.slot(0)?;
        let polynomial = b.ctx.lambda(1, build::polynomial(k, b, s, slot)?)?;
        for j in 0..boxes.len() {
            let location = boxes.location(j).expect("root isolation index in range");
            let z = b
                .ctx
                .construct(root_fn, &[polynomial, b.integer(j as i64)?])?;
            if !visit(location, z)? {
                return Ok(Some(false));
            }
        }
        Ok(Some(true))
    }
}

fn exp_jet(
    b: &Builder<'_, '_>,
    slope: Expr,
    value: Expr,
    count: usize,
) -> Result<Vec<Expr>, Error> {
    let mut jet = vec![value];
    for n in 1..count {
        jet.push(b.divide(b.multiply(&[jet[n - 1], slope])?, b.integer(n as i64)?)?);
    }
    Ok(jet)
}

/// Expand P(α+t) / ((s(α+t)/t)^m q(α+t)) modulo t^m, where
/// Q=s^m q. The requested coefficient of t^-1 can subsequently be read
/// for any weight analytic at α by a single convolution.
fn local(k: &RationalField<'_, '_>, a: &Q, d: &Q, s: &Q, m: usize) -> Result<Vec<Q>, Error> {
    let (q, rem) = p::divide_with_remainder(k, d, &p::power(k, s, m as u32)?)?;
    debug_assert!(rem.is_zero());
    let field = &ExtensionField::new(k, s)?;
    let alpha = field.generator()?;
    let t = Polynomial::new(field, vec![alpha, field.one()]);
    let expansion = |source: &Q, length: usize| -> Result<Polynomial<Q>, Error> {
        let mut result = Polynomial::zero();
        for c in source.coefficients().iter().rev() {
            let sum = p::add(
                field,
                &p::multiply(field, &result, &t)?,
                &Polynomial::constant(field, field.embed(c)),
            )?;
            result = Polynomial::new(
                field,
                sum.coefficients().iter().take(length).cloned().collect(),
            );
        }
        Ok(result)
    };
    let s = expansion(s, m + 1)?;
    let s = Polynomial::new(field, s.coefficients()[1..].to_vec());
    let den = p::multiply(field, &p::power(field, &s, m as u32)?, &expansion(&q, m)?)?;
    let num = expansion(a, m)?;
    let inv = field.inverse(&den.coefficient(field, 0))?;
    let mut coefs: Vec<Q> = Vec::with_capacity(m);
    for j in 0..m {
        let mut r = num.coefficient(field, j);
        for (n, c) in coefs.iter().enumerate() {
            r = field.subtract(&r, &field.multiply(c, &den.coefficient(field, j - n))?)?;
        }
        coefs.push(field.multiply(&r, &inv)?);
    }
    Ok(coefs)
}
