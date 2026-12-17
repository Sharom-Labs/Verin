//! The lower field Q(x), represented by ParameterField with x in slot 0.
//! Convert to dense polynomials only for Euclidean algorithms in x.
use super::*;
use crate::{field::RationalField, polynomial::Pair};
use cedar_kernel::Rational;
use cedar_polynomials::MultivariateIntegerPolynomial;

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
fn parts(q: &RationalField<'_, '_>, f: &F) -> Result<Pair<Rational>, Error> {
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
    let d = |p: &MultivariateIntegerPolynomial| {
        p.derivative(0, k.ctx.run())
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
fn reduce(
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
        while let Some(n) = r.degree() {
            let Some((pre, image)) = pivots.get(&n) else {
                break;
            };
            let c = q.divide(&r.leading_coefficient(q), &image.leading_coefficient(q))?;
            r = p::subtract(q, &r, &p::scale(q, image, &c)?)?;
            b = p::subtract(q, &b, &p::scale(q, pre, &c)?)?;
        }
        if target {
            return Ok((b, r));
        }
        if let Some(n) = r.degree() {
            pivots.insert(n, (b, r));
        }
    }
    unreachable!()
}
pub(super) fn exponential(k: &K<'_, '_>, h: &F, f: &F) -> Result<Option<F>, Error> {
    let q = &RationalField { ctx: k.ctx };
    let (a, d) = parts(q, f)?;
    let (h, den) = parts(q, h)?;
    if h.is_zero() {
        return Ok(None);
    }
    let (b, r) = if den.degree() == Some(0) {
        reduce(q, &h, &a, &d)?
    } else {
        let limit = d.degree_or_zero().max(a.degree_or_zero() + 1);
        if limit > 128 {
            return Ok(None);
        }
        let v = p::multiply(q, &den, &d)?;
        let m = p::subtract(
            q,
            &p::multiply(q, &h, &d)?,
            &p::multiply(q, &den, &p::derivative(q, &d)?)?,
        )?;
        image_reduction(q, &v, &m, &p::multiply(q, &a, &v)?, limit)?
    };
    if !r.is_zero() {
        return Ok(None);
    }
    k.divide(&lift(k, &b)?, &lift(k, &d)?).map(Some)
}

/// A standalone witness for a single exponential mode. Never infer a
/// negative answer from failure to construct a primitive.
pub(crate) fn obstruction(b: &Builder<'_, '_>, e: Expr) -> Result<Option<Vec<Expr>>, Error> {
    let ctx = b.ctx;
    let x = b.variable;
    if !matches!(ctx.view(x)?, NodeView::Symbol(_)) {
        return Ok(None);
    }
    let mut factors = args(ctx, e, B::Multiply)?;
    let mut exponent = None;
    for (j, &t) in factors.iter().enumerate() {
        if let NodeView::Call {
            function,
            arguments: &[u],
        } = ctx.view(t)?
            && function == B::Exp.id()
        {
            exponent = Some((j, u));
            break;
        }
    }
    let Some((j, u)) = exponent else {
        return Ok(None);
    };
    factors.remove(j);
    let c = b.multiply(&factors)?;
    let mut dep = Dependence::new(x);
    for v in [u, c] {
        if !reading::parameters(ctx, &mut dep, v)?.is_some_and(|ps| ps.is_empty()) {
            return Ok(None);
        }
    }
    let k = &K::new(ctx, 0);
    let q = &RationalField { ctx };
    let read = |v| {
        let f = reading::read(k, &dep, &[], v)?;
        let to_q = |p: &P| {
            p::map(k, q, p, |c| {
                k.as_rational(c)
                    .ok_or_else(|| crate::internal("expected a rational coefficient"))
            })
        };
        rational::lowest_terms(q, &to_q(&f.numerator)?, &to_q(&f.denominator)?)
    };
    let original = u;
    let (u, den) = read(u)?;
    if den.degree() != Some(0) || u.degree_or_zero() == 0 {
        return Ok(None);
    }
    let (a, d) = read(c)?;
    let (v, r) = reduce(q, &p::derivative(q, &u)?, &a, &d)?;
    if r.is_zero() {
        return Ok(None);
    }
    let mut payload = vec![e, x, original];
    for p in [u, a, d, v] {
        let cs = p
            .coefficients()
            .iter()
            .map(|c| b.rational(c))
            .collect::<Result<Vec<_>, _>>()?;
        payload.push(ctx.construct_builtin(B::Tuple, &cs)?);
    }
    Ok(Some(payload))
}

/// Limited integration: f = Dv + c Du/u. The square-free proper part
/// after Hermite reduction is unique; Du/u already has just simple poles.
/// Thus its ratio to the remainder must be constant, not merely rational.
pub(super) fn limited(k: &K<'_, '_>, h: &F, f: &F) -> Result<Option<(F, F)>, Error> {
    let q = &RationalField { ctx: k.ctx };
    let (a, d) = parts(q, f)?;
    let (poly, proper) = p::divide_with_remainder(q, &a, &d)?;
    let reduced = rational::hermite::reduce(q, &proper, &d)?;
    let r = k.divide(
        &lift(k, &reduced.remaining)?,
        &lift(k, &reduced.squarefree)?,
    )?;
    let c = k.divide(&r, h)?;
    if k.as_rational(&c).is_none() {
        return Ok(None);
    }
    let v = k.add(
        &lift(k, &p::antiderivative(q, &poly)?)?,
        &k.divide(
            &lift(k, &reduced.numerator)?,
            &lift(k, &reduced.denominator)?,
        )?,
    )?;
    Ok(Some((v, c)))
}

pub(super) fn integrate(b: &Builder<'_, '_>, f: &F) -> Result<Option<Expr>, Error> {
    let q = &RationalField { ctx: b.ctx };
    let (a, d) = parts(q, f)?;
    build::antiderivative(q, b, &rational::integrate(q, &a, &d)?)
}
