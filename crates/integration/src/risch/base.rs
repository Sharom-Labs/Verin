//! The lower field Q(x), represented by ParameterField with x in slot 0.
//! Convert to dense polynomials only for Euclidean algorithms in x.
use super::*;
use crate::{field::RationalField, polynomial::Pair, rational::Factoring};
use verin_kernel::Rational;
use verin_polynomials::MultivariateIntegerPolynomial;

#[path = "../../../polynomials/src/dense_budget.rs"]
mod budget;

pub(super) fn dense(
    k: &RationalField<'_, '_>,
    p: &MultivariateIntegerPolynomial,
) -> Result<Polynomial<Rational>, Error> {
    let mut v = Vec::new();
    for (m, c) in p.terms() {
        let n = m.exponents()[0] as usize;
        if n >= budget::MAX_SLOTS {
            return Err(crate::polynomial_error(
                verin_polynomials::PolynomialError::Undecided,
            ));
        }
        if v.len() <= n {
            v.resize(n + 1, Rational::ZERO);
        }
        v[n] = Rational::from_integer(c.clone());
    }
    Ok(Polynomial::new(k, v))
}
pub(super) fn parts(q: &RationalField<'_, '_>, f: &F) -> Result<Pair<Rational>, Error> {
    rational::lowest_terms(q, &dense(q, &f.numerator)?, &dense(q, &f.denominator)?)
}
fn lift(k: &K<'_, '_>, p: &Polynomial<Rational>) -> Result<F, Error> {
    let x = k.parameter(0)?;
    let mut a = k.zero();
    for c in p.coefficients().iter().rev() {
        a = k.add(&k.multiply(&a, &x)?, &k.rational(c))?;
    }
    Ok(a)
}

pub(super) fn derive(k: &K<'_, '_>, f: &F) -> Result<F, Error> {
    partial(k, f, 0)
}

pub(super) fn partial(k: &K<'_, '_>, f: &F, index: usize) -> Result<F, Error> {
    let d = |p: &MultivariateIntegerPolynomial| {
        p.derivative(index, k.ctx.run())
            .map_err(crate::polynomial_error)
    };
    let a = k.polynomial_fraction(d(&f.numerator)?, f.denominator.clone())?;
    let b = k.polynomial_fraction(d(&f.denominator)?, f.denominator.clone())?;
    k.subtract(&a, &k.multiply(f, &b)?)
}

/// Rational Risch equation y' + h y = a/d, h a nonzero polynomial.
/// Differentiation raises every finite pole order exactly once, so d
/// clears all poles of y. For y=b/d, solve d b' + (hd-d') b = a d.
/// Every nonzero image has degree deg(hd)+deg(b); the nonzero remainder
/// below deg(hd) is therefore an obstruction over *any* constant extension.
pub(crate) fn reduce<C: Field>(
    q: &C,
    h: &Polynomial<C::Element>,
    a: &Polynomial<C::Element>,
    g: &Polynomial<C::Element>,
) -> Result<Pair<C::Element>, Error> {
    let mut rhs = p::multiply(q, a, g)?;
    let m = p::subtract(q, &p::multiply(q, h, g)?, &p::derivative(q, g)?)?;
    let mut b = Polynomial::zero();
    while let Some(n) = rhs.degree() {
        q.check()?;
        let Some(j) = n.checked_sub(m.degree_or_zero()) else {
            break;
        };
        let c = q.divide(&rhs.leading_coefficient(q), &m.leading_coefficient(q))?;
        let t = Polynomial::monomial(q, c, j);
        let image = p::add(
            q,
            &p::multiply(q, &m, &t)?,
            &p::multiply(q, g, &p::derivative(q, &t)?)?,
        )?;
        rhs = p::subtract(q, &rhs, &image)?;
        b = p::add(q, &b, &t)?;
    }
    Ok((b, rhs))
}

/// For L(b)=v b'+m b the top degree of L(x^j) is j+shift,
/// except at the at most one integer j where the leading coefficient
/// vanishes. Eliminate that column once, then reduce any right side
/// against these distinct pivots without building the polynomial image.
struct Image<'a, C: Field> {
    v: &'a Polynomial<C::Element>,
    m: &'a Polynomial<C::Element>,
    shift: usize,
    derivative: C::Element,
    multiplier: C::Element,
    limit: usize,
    exceptional: Option<Pair<C::Element>>,
}

impl<'a, C: Field> Image<'a, C> {
    fn new(
        q: &C,
        v: &'a Polynomial<C::Element>,
        m: &'a Polynomial<C::Element>,
        limit: usize,
        resonance: impl FnOnce(&C, &C::Element, &C::Element) -> Result<Option<usize>, Error>,
    ) -> Result<Self, Error> {
        let derivative_degree = v.degree_or_zero().checked_sub(1);
        let shift = derivative_degree.max(m.degree()).unwrap_or(0);
        let mut image = Self {
            v,
            m,
            shift,
            derivative: if derivative_degree == Some(shift) {
                v.leading_coefficient(q)
            } else {
                q.zero()
            },
            multiplier: m.coefficient(q, shift),
            limit,
            exceptional: None,
        };
        if !q.is_zero(&image.derivative)
            && let Some(j) =
                resonance(q, &image.multiplier, &image.derivative)?.filter(|&j| j <= limit)
        {
            let mut rhs = Vec::new();
            image.add_image(q, &mut rhs, j, &q.one())?;
            let (known, reduced) = image.project(q, &Polynomial::new(q, rhs))?;
            if !reduced.is_zero() {
                image.exceptional = Some((
                    p::subtract(q, &Polynomial::monomial(q, q.one(), j), &known)?,
                    reduced,
                ));
            }
        }
        Ok(image)
    }

    fn add_image(
        &self,
        q: &C,
        coefficients: &mut Vec<C::Element>,
        j: usize,
        c: &C::Element,
    ) -> Result<(), Error> {
        Self::add_scaled(q, coefficients, self.m, j, c)?;
        if j != 0 {
            Self::add_scaled(
                q,
                coefficients,
                self.v,
                j - 1,
                &q.multiply(c, &q.integer(j as i64)?)?,
            )?;
        }
        Ok(())
    }

    fn add_scaled(
        q: &C,
        coefficients: &mut Vec<C::Element>,
        poly: &Polynomial<C::Element>,
        shift: usize,
        c: &C::Element,
    ) -> Result<(), Error> {
        for (i, a) in poly
            .coefficients()
            .iter()
            .enumerate()
            .filter(|(_, a)| !q.is_zero(a))
        {
            let j = i + shift;
            if j >= coefficients.len() {
                coefficients.resize(j + 1, q.zero());
            }
            coefficients[j] = q.add(&coefficients[j], &q.multiply(a, c)?)?;
        }
        Ok(())
    }

    /// Return both a preimage and a canonical remainder, so affine
    /// right sides can be compared in the quotient by the image.
    fn project(&self, q: &C, rhs: &Polynomial<C::Element>) -> Result<Pair<C::Element>, Error> {
        if self.v.degree() == Some(0) && self.m.is_zero() {
            return Ok((
                p::scale(
                    q,
                    &p::antiderivative(q, rhs)?,
                    &q.inverse(&self.v.leading_coefficient(q))?,
                )?,
                Polynomial::zero(),
            ));
        }
        let mut rhs = rhs.coefficients().to_vec();
        let mut preimage = Vec::new();
        let mut remainder = Vec::new();
        while let Some(n) = rhs.len().checked_sub(1) {
            q.check()?;
            let c = rhs[n].clone();
            if q.is_zero(&c) {
                rhs.pop();
                continue;
            }
            if let Some((x, image)) = &self.exceptional
                && image.degree() == Some(n)
            {
                let c = q.divide(&c, &image.leading_coefficient(q))?;
                Self::add_scaled(q, &mut rhs, image, 0, &q.negate(&c)?)?;
                Self::add_scaled(q, &mut preimage, x, 0, &c)?;
                continue;
            }
            if let Some(j) = n.checked_sub(self.shift).filter(|&j| j <= self.limit) {
                let leading = q.add(
                    &self.multiplier,
                    &q.multiply(&self.derivative, &q.integer(j as i64)?)?,
                )?;
                if !q.is_zero(&leading) {
                    let c = q.divide(&c, &leading)?;
                    Self::add_scaled(q, &mut preimage, &Polynomial::constant(q, q.one()), j, &c)?;
                    self.add_image(q, &mut rhs, j, &q.negate(&c)?)?;
                    continue;
                }
            }
            if remainder.is_empty() {
                remainder.resize(n + 1, q.zero());
            }
            remainder[n] = c;
            rhs.pop();
        }
        Ok((Polynomial::new(q, preimage), Polynomial::new(q, remainder)))
    }
}

fn rational_resonance(
    q: &RationalField<'_, '_>,
    multiplier: &Rational,
    derivative: &Rational,
) -> Result<Option<usize>, Error> {
    let index = q.divide(&multiplier.negate(), derivative)?;
    Ok(if index.is_integer() {
        index
            .numerator()
            .to_i64()
            .and_then(|j| usize::try_from(j).ok())
    } else {
        None
    })
}

/// Solve y' + (u/v)' y = a/d over an exact constant field. The
/// caller has already differentiated and reduced the nonconstant u/v.
/// An exact derivative has no simple poles, so a pole of y always
/// gives a strictly higher pole of the right side. Thus d clears y.
pub(super) fn exact_exponential<C: Field>(
    k: &C,
    [h, den]: [&Polynomial<C::Element>; 2],
    [a, d]: [&Polynomial<C::Element>; 2],
) -> Result<Pair<C::Element>, Error> {
    if den.degree() == Some(0) {
        return reduce(k, h, a, d);
    }
    // For y=b/d the equation is V b' + M b = a V. At infinity
    // h/den either has a polynomial part or vanishes at least as
    // x^-2. In the first case all leading degrees are distinct; in
    // the second the only canceled leading mode is n=deg(d).
    let v = p::multiply(k, den, d)?;
    let m = p::subtract(
        k,
        &p::multiply(k, h, d)?,
        &p::multiply(k, den, &p::derivative(k, d)?)?,
    )?;
    let limit = a.degree_or_zero().saturating_add(1).max(d.degree_or_zero());
    let image = Image::new(k, &v, &m, limit, |_, _, _| Ok(Some(d.degree_or_zero())))?;
    image.project(k, &p::multiply(k, a, &v)?)
}

/// At a simple pole of H, a rational y can have a pole larger than
/// the one already allowed by the right hand side only when its order
/// equals the residue of H. Such orders are positive integer roots of
/// the residue resultant. At multiple poles Hy strictly dominates Dy.
fn pole_denominator(
    q: &RationalField<'_, '_>,
    h: &Polynomial<Rational>,
    den: &Polynomial<Rational>,
    input: &Polynomial<Rational>,
) -> Result<Option<Polynomial<Rational>>, Error> {
    let factors = p::square_free(q, den)?;
    let Some(simple) = factors.first().filter(|p| p.degree_or_zero() != 0) else {
        return Ok(Some(input.clone()));
    };
    let dh = p::derivative(q, den)?;
    let residues = rational::logarithm::resultant_in_t(q, h, simple, &dh)?;
    let mut bound = input.clone();
    for value in q.irreducible_factors(&residues)? {
        if value.degree() != Some(1) {
            continue;
        }
        let n = q.divide(&value.coefficient(q, 0).negate(), &value.coefficient(q, 1))?;
        if !n.is_integer() || n.signum() <= 0 {
            continue;
        }
        let Some(n) = n.numerator().to_i64().filter(|&n| n <= 128) else {
            return Ok(None);
        };
        let prime = p::gcd(
            q,
            simple,
            &p::subtract(q, h, &p::scale(q, &dh, &q.integer(n)?)?)?,
        )?;
        let power = p::power(q, &prime, n as u32)?;
        let shared = p::gcd(q, &bound, &power)?;
        bound = p::multiply(q, &bound, &p::divide_with_remainder(q, &power, &shared)?.0)?;
    }
    Ok(Some(bound))
}

/// For y=b/d, the highest power of Dy+Hy cannot cancel if H is
/// bounded away from zero at infinity or grows. For H~c/x it can
/// cancel at deg(b)=deg(d)-c; for H=o(1/x) use c=0.
fn degree_limit(
    q: &RationalField<'_, '_>,
    h: &Polynomial<Rational>,
    den: &Polynomial<Rational>,
    d: &Polynomial<Rational>,
    rhs_degree: usize,
) -> Result<Option<usize>, Error> {
    let mut limit = rhs_degree.saturating_add(1);
    if h.degree_or_zero() < den.degree_or_zero() || h.is_zero() {
        limit = limit.max(d.degree_or_zero());
        if h.degree().is_some_and(|n| n + 1 == den.degree_or_zero()) {
            let c = q.divide(&h.leading_coefficient(q), &den.leading_coefficient(q))?;
            let n = q.subtract(&q.integer(d.degree_or_zero() as i64)?, &c)?;
            if n.is_integer() && n.signum() >= 0 {
                let Some(n) = n.numerator().to_i64().and_then(|n| usize::try_from(n).ok()) else {
                    return Ok(None);
                };
                // Unlike the input degree, a resonance can encode a
                // huge dense degree in a single small rational number.
                if n > limit.max(128) {
                    return Ok(None);
                }
                limit = limit.max(n);
            }
        }
    }
    Ok(Some(limit))
}

/// `None` is reserved for an unsupported equation or a resource cutoff;
/// `Err(degree)` is an exact obstruction, not a search failure.
pub(super) fn exponential(k: &K<'_, '_>, h: &F, f: &F) -> Result<Option<Result<F, usize>>, Error> {
    let q = &RationalField { ctx: k.ctx };
    let (a, d) = parts(q, f)?;
    let (h, den) = parts(q, h)?;
    let (b, r, d) = if den.degree() == Some(0) && !h.is_zero() {
        let (b, r) = reduce(q, &h, &a, &d)?;
        (b, r, d)
    } else {
        let Some(bound) = pole_denominator(q, &h, &den, &d)? else {
            return Ok(None);
        };
        let a = p::multiply(q, &a, &p::divide_with_remainder(q, &bound, &d)?.0)?;
        let d = bound;
        let Some(limit) = degree_limit(q, &h, &den, &d, a.degree_or_zero())? else {
            return Ok(None);
        };
        let v = p::multiply(q, &den, &d)?;
        let m = p::subtract(
            q,
            &p::multiply(q, &h, &d)?,
            &p::multiply(q, &den, &p::derivative(q, &d)?)?,
        )?;
        let (b, r) = Image::new(q, &v, &m, limit, rational_resonance)?
            .project(q, &p::multiply(q, &a, &v)?)?;
        (b, r, d)
    };
    if let Some(degree) = r.degree() {
        return Ok(Some(Err(degree)));
    }
    Ok(Some(Ok(k.divide(&lift(k, &b)?, &lift(k, &d)?)?)))
}

/// Reduce all columns through a common polynomial image. The residual
/// columns have the same clearing multiplier, so linear constraints on them
/// are equivalent to solvability of the original affine family.
pub(super) fn exponential_columns(
    k: &K<'_, '_>,
    h: &F,
    rhs: &[F],
) -> Result<Option<Vec<(F, F)>>, Error> {
    let q = &RationalField { ctx: k.ctx };
    let parts = rhs
        .iter()
        .map(|f| parts(q, f))
        .collect::<Result<Vec<_>, _>>()?;
    let mut d = Polynomial::constant(q, q.one());
    for (_, divisor) in &parts {
        let common = p::gcd(q, &d, divisor)?;
        d = p::multiply(q, &d, &p::divide_with_remainder(q, divisor, &common)?.0)?;
    }
    let (h, den) = self::parts(q, h)?;
    let Some(d) = pole_denominator(q, &h, &den, &d)? else {
        return Ok(None);
    };
    let targets = parts
        .iter()
        .map(|(a, d0)| p::multiply(q, a, &p::divide_with_remainder(q, &d, d0)?.0))
        .collect::<Result<Vec<_>, _>>()?;
    let degree = targets
        .iter()
        .map(Polynomial::degree_or_zero)
        .max()
        .unwrap_or(0);
    let Some(limit) = degree_limit(q, &h, &den, &d, degree)? else {
        return Ok(None);
    };
    let v = p::multiply(q, &den, &d)?;
    let m = p::subtract(
        q,
        &p::multiply(q, &h, &d)?,
        &p::multiply(q, &den, &p::derivative(q, &d)?)?,
    )?;
    let image = Image::new(q, &v, &m, limit, rational_resonance)?;
    let divisor = lift(k, &d)?;
    let reduce = |a| {
        let (b, r) = image.project(q, &p::multiply(q, &a, &v)?)?;
        Ok((k.divide(&lift(k, &b)?, &divisor)?, lift(k, &r)?))
    };
    targets
        .into_iter()
        .map(reduce)
        .collect::<Result<_, _>>()
        .map(Some)
}

type AffineSolution = ([F; 2], Option<F>);

/// Solve a rational-coefficient RDE with right hand side f0 + c*f1.
/// The coefficient h is a nonzero rational derivative, so the homogeneous
/// rational equation has no nonzero solution. Use the same polynomial
/// image reduction for both right hand sides, then solve for c over Q.
pub(super) fn exponential_affine(
    k: &K<'_, '_>,
    h: &F,
    f: [&F; 2],
) -> Result<Option<Result<AffineSolution, usize>>, Error> {
    let q = &RationalField { ctx: k.ctx };
    let (a0, d0) = parts(q, f[0])?;
    let (a1, d1) = parts(q, f[1])?;
    let d = p::multiply(q, &d0, &d1)?;
    let a0 = p::multiply(q, &a0, &d1)?;
    let a1 = p::multiply(q, &a1, &d0)?;
    let (h, den) = parts(q, h)?;
    let Some(bound) = pole_denominator(q, &h, &den, &d)? else {
        return Ok(None);
    };
    let scale = p::divide_with_remainder(q, &bound, &d)?.0;
    let a0 = p::multiply(q, &a0, &scale)?;
    let a1 = p::multiply(q, &a1, &scale)?;
    let d = bound;
    let Some(limit) = degree_limit(
        q,
        &h,
        &den,
        &d,
        a0.degree_or_zero().max(a1.degree_or_zero()),
    )?
    else {
        return Ok(None);
    };
    let v = p::multiply(q, &den, &d)?;
    let m = p::subtract(
        q,
        &p::multiply(q, &h, &d)?,
        &p::multiply(q, &den, &p::derivative(q, &d)?)?,
    )?;
    let image = Image::new(q, &v, &m, limit, rational_resonance)?;
    let (b0, r0) = image.project(q, &p::multiply(q, &a0, &v)?)?;
    let (b1, r1) = image.project(q, &p::multiply(q, &a1, &v)?)?;
    let constraint = if r1.is_zero() {
        if let Some(degree) = r0.degree() {
            return Ok(Some(Err(degree)));
        }
        None
    } else {
        let c = q
            .divide(&r0.leading_coefficient(q), &r1.leading_coefficient(q))?
            .negate();
        if !p::add(q, &r0, &p::scale(q, &r1, &c)?)?.is_zero() {
            return Ok(Some(Err(r0.degree_or_zero().max(r1.degree_or_zero()))));
        }
        Some(k.rational(&c))
    };
    let d = lift(k, &d)?;
    Ok(Some(Ok((
        [k.divide(&lift(k, &b0)?, &d)?, k.divide(&lift(k, &b1)?, &d)?],
        constraint,
    ))))
}

/// Limited integration: f = Dv + c Du/u. The square-free proper part
/// after Hermite reduction is unique; Du/u already has just simple poles.
/// Thus its ratio to the remainder must be constant, not merely rational.
pub(super) fn limited(k: &K<'_, '_>, h: &F, f: &F) -> Result<Option<(F, F)>, Error> {
    let (v, residue) = primitive_part(k, f)?;
    if k.is_zero(&residue) {
        return Ok(Some((v, k.zero())));
    }
    if k.is_zero(h) {
        return Ok(None);
    }
    let c = k.divide(&residue, h)?;
    if k.is_constant(&c) {
        return Ok(Some((v, c)));
    }
    // A descended rate can contain an exact derivative. For example,
    // Dlog(x*exp(x)) descends through exp(x) to 1/x+1. Test proportionality
    // in the quotient by rational derivatives, not against the raw rate.
    let (primitive, remaining) = primitive_part(k, h)?;
    if k.is_zero(&remaining) {
        return Ok(None);
    }
    let c = k.divide(&residue, &remaining)?;
    if !k.is_constant(&c) {
        return Ok(None);
    }
    Ok(Some((k.subtract(&v, &k.multiply(&c, &primitive)?)?, c)))
}

/// A rational primitive, not an elementary one. A nonzero proper
/// square-free part is an exact obstruction to rational integration.
pub(super) fn primitive(k: &K<'_, '_>, f: &F) -> Result<Option<F>, Error> {
    let q = &RationalField { ctx: k.ctx };
    let (a, d) = parts(q, f)?;
    let (poly, proper) = p::divide_with_remainder(q, &a, &d)?;
    let r = rational::hermite::reduce(q, &proper, &d)?;
    if !r.remaining.is_zero() {
        return Ok(None);
    }
    k.add(
        &lift(k, &p::antiderivative(q, &poly)?)?,
        &k.divide(&lift(k, &r.numerator)?, &lift(k, &r.denominator)?)?,
    )
    .map(Some)
}

/// The rational part and the unique proper square-free residue part of f.
/// Keep the latter as a rational function for linear conditions on constants.
pub(super) fn primitive_part(k: &K<'_, '_>, f: &F) -> Result<(F, F), Error> {
    let q = &RationalField { ctx: k.ctx };
    let (a, d) = parts(q, f)?;
    if d.degree_or_zero() == 1 && a.degree_or_zero() == 0 {
        return Ok((k.zero(), f.clone()));
    }
    let (poly, proper) = p::divide_with_remainder(q, &a, &d)?;
    let r = rational::hermite::reduce(q, &proper, &d)?;
    let value = k.add(
        &lift(k, &p::antiderivative(q, &poly)?)?,
        &k.divide(&lift(k, &r.numerator)?, &lift(k, &r.denominator)?)?,
    )?;
    let residue = k.divide(&lift(k, &r.remaining)?, &lift(k, &r.squarefree)?)?;
    Ok((value, residue))
}

pub(super) fn integrate(b: &Builder<'_, '_>, f: &F) -> Result<Option<Expr>, Error> {
    let q = &RationalField { ctx: b.ctx };
    let (a, d) = parts(q, f)?;
    build::antiderivative(q, b, &rational::integrate(q, &a, &d)?)
}
