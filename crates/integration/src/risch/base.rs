//! The lower field Q(x), represented by ParameterField with x in slot 0.
//! Convert to dense polynomials only for Euclidean algorithms in x.
use super::*;
use crate::{field::RationalField, polynomial::Pair, rational::Factoring};
use verin_kernel::Rational;
use verin_polynomials::MultivariateIntegerPolynomial;

fn dense(k: &RationalField<'_, '_>, p: &MultivariateIntegerPolynomial) -> Polynomial<Rational> {
    let mut v = Vec::new();
    for (m, c) in p.terms() {
        let n = m.exponents()[0] as usize;
        if v.len() <= n {
            v.resize(n + 1, Rational::ZERO);
        }
        v[n] = Rational::from_integer(c.clone());
    }
    Polynomial::new(k, v)
}
pub(super) fn parts(q: &RationalField<'_, '_>, f: &F) -> Result<Pair<Rational>, Error> {
    rational::lowest_terms(q, &dense(q, &f.numerator), &dense(q, &f.denominator))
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
pub(super) fn reduce(
    q: &RationalField<'_, '_>,
    h: &Polynomial<Rational>,
    a: &Polynomial<Rational>,
    g: &Polynomial<Rational>,
) -> Result<Pair<Rational>, Error> {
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

/// For a rational exponent u, every pole of h=u' is multiple. Thus d
/// still clears all poles of y. At infinity h has a polynomial part or
/// decays at least quadratically: if deg b > deg d then deg b ≤ deg a+1.
/// Echelonize the images of 1,…,x^limit under vD+m, retaining their
/// preimages; this also covers resonance at deg b = deg d.
fn image_reduction(
    q: &RationalField<'_, '_>,
    v: &Polynomial<Rational>,
    m: &Polynomial<Rational>,
    rhs: &Polynomial<Rational>,
    limit: usize,
) -> Result<Pair<Rational>, Error> {
    let mut pivots = std::collections::BTreeMap::<usize, Pair<Rational>>::new();
    for j in 0..=limit + 1 {
        q.check()?;
        let target = j > limit;
        let mut b = if target {
            Polynomial::zero()
        } else {
            Polynomial::monomial(q, q.one(), j)
        };
        let mut r = if target {
            p::negate(q, rhs)?
        } else {
            p::add(
                q,
                &p::multiply(q, m, &b)?,
                &p::multiply(q, v, &p::derivative(q, &b)?)?,
            )?
        };
        let mut remainder = Polynomial::zero();
        while let Some(n) = r.degree() {
            let coefficient = r.leading_coefficient(q);
            if let Some((pre, image)) = pivots.get(&n) {
                let c = q.divide(&coefficient, &image.leading_coefficient(q))?;
                r = p::subtract(q, &r, &p::scale(q, image, &c)?)?;
                b = p::subtract(q, &b, &p::scale(q, pre, &c)?)?;
            } else if target {
                // A gap in the pivot degrees does not mean the terms
                // below it are irreducible. Return a linear projection
                // onto the entire complement for affine right sides.
                let term = Polynomial::monomial(q, coefficient, n);
                r = p::subtract(q, &r, &term)?;
                remainder = p::add(q, &remainder, &term)?;
            } else {
                break;
            }
        }
        if target {
            return Ok((b, remainder));
        }
        if let Some(n) = r.degree() {
            pivots.insert(n, (b, r));
        }
    }
    unreachable!()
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
                let Some(n) = n.numerator().to_i64().filter(|&n| n <= 128) else {
                    return Ok(None);
                };
                limit = limit.max(n as usize);
            }
        }
    }
    Ok((limit <= 128).then_some(limit))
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
        let (b, r) = image_reduction(q, &v, &m, &p::multiply(q, &a, &v)?, limit)?;
        (b, r, d)
    };
    if let Some(degree) = r.degree() {
        return Ok(Some(Err(degree)));
    }
    Ok(Some(Ok(k.divide(&lift(k, &b)?, &lift(k, &d)?)?)))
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
    let (b0, r0) = image_reduction(q, &v, &m, &p::multiply(q, &a0, &v)?, limit)?;
    let (b1, r1) = image_reduction(q, &v, &m, &p::multiply(q, &a1, &v)?, limit)?;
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
