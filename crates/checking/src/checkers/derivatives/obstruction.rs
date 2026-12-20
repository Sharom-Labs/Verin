//! Liouville's theorem for a transcendental exponential t=exp(p),
//! p nonconstant polynomial, forces the coefficient of t to come from
//! D(yt), y rational: logarithmic derivatives are bounded at t=infinity.
//! For y'+p'y=a/d, d clears every finite pole of y. Verify a witness b
//! leaving a nonzero remainder of degree < deg(p'd); the image of any
//! nonzero correction to b has degree at least deg(p'd). This checker
//! uses neither the integrator's field representation nor its solver.
use super::super::polynomial::same_rational_function;
use verin_kernel::{
    BuiltinFunction as B, Certificate, Ctx, Error, EvidenceLevel as Level, Expr, NodeView, Rational,
};
use verin_polynomials::RationalPolynomial as Poly;

pub(crate) const KIND: &str = "not_elementary";

pub(crate) const CHECKS: super::super::Checks = super::super::Checks {
    verified: false,
    operations: &[],
    certificates: &[(KIND, Some(check))],
};
fn polynomial(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Poly>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if function != B::Tuple.id() {
        return Ok(None);
    }
    let mut cs = Vec::new();
    for &c in arguments {
        cs.push(match ctx.view(c)? {
            NodeView::Integer(n) => Rational::from_integer(n.clone()),
            NodeView::Rational(r) => r.clone(),
            _ => return Ok(None),
        });
    }
    Ok(Some(Poly::new(cs)))
}
fn expression(ctx: &Ctx<'_>, x: Expr, p: &Poly) -> Result<Expr, Error> {
    if p.is_zero() {
        return ctx.integer(verin_kernel::Integer::ZERO);
    }
    let mut terms = vec![];
    for (n, c) in p.coefficients().iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let coefficient = ctx.rational(c.clone())?;
        if n == 0 {
            terms.push(coefficient);
            continue;
        }
        let power = ctx.power(x, ctx.integer(verin_kernel::Integer::from_i64(n as i64))?)?;
        terms.push(ctx.construct_builtin(B::Multiply, &[coefficient, power])?);
    }
    ctx.construct_builtin(B::Add, &terms)
}
/// Numerator of (p/q)' over q². Nonvanishing is an exact test for
/// nonconstancy in characteristic zero, even without cancellation.
fn wronskian(ctx: &Ctx<'_>, p: &Poly, q: &Poly) -> Result<Poly, Error> {
    let r = ctx.run();
    Ok(p.derivative(r)?
        .multiply(q, r)?
        .subtract(&p.multiply(&q.derivative(r)?, r)?, r)?)
}
fn squarefree(ctx: &Ctx<'_>, p: &Poly) -> Result<bool, Error> {
    let (mut a, mut b) = (p.clone(), p.derivative(ctx.run())?);
    while !b.is_zero() {
        let (_, r) = a
            .divide_with_remainder(&b, ctx.run())
            .map_err(|e| match e {
                verin_polynomials::PolynomialError::Interrupted(i) => i.into(),
                _ => Error::new(verin_kernel::ErrorKind::Internal, e.to_string()),
            })?;
        a = b;
        b = r;
    }
    Ok(a.degree() == Some(0))
}
fn value(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, .. } => value,
        _ => e,
    })
}

/// `[f,x,t,U,V,A,D,...]` with t=exp(U/V) or log(U/V). A single
/// additional polynomial is the exponential preimage witness, two are
/// a simple pole's location, none means a log limited-integration test.
pub(crate) fn check(ctx: &Ctx<'_>, cert: &Certificate) -> Result<Level, Error> {
    let &[f, x, t, ref tail @ ..] = cert.payload.as_slice() else {
        return Ok(Level::Failed);
    };
    let NodeView::Call {
        function,
        arguments: &[arg],
    } = ctx.view(t)?
    else {
        return Ok(Level::Failed);
    };
    let NodeView::Call {
        function: head,
        arguments: &[input, variable, result],
    } = ctx.view(cert.claim)?
    else {
        return Ok(Level::Failed);
    };
    let integral = matches!(ctx.view(result)?, NodeView::Call { function, arguments }
        if Some(function) == ctx.registry().function("integral") && arguments == [f, x]);
    let exp = function == B::Exp.id();
    if (!exp && function != B::Log.id())
        || !matches!(ctx.view(x)?, NodeView::Symbol(_))
        || head != B::Tuple.id()
        || input != f
        || variable != x
        || !integral
        || !cert.cites.is_empty()
        || !(4..=6).contains(&tail.len())
    {
        return Ok(Level::Failed);
    }
    let mut polys = Vec::new();
    for &e in tail {
        let Some(p) = polynomial(ctx, e)? else {
            return Ok(Level::Failed);
        };
        polys.push(p);
    }
    let [u, v, a, d, extra @ ..] = polys.as_slice() else {
        return Ok(Level::Failed);
    };
    let run = ctx.run();
    let h = wronskian(ctx, u, v)?;
    if h.is_zero() || a.is_zero() || d.is_zero() {
        return Ok(Level::Failed);
    }
    let at = |p| expression(ctx, x, p);
    let mul = |es: &[Expr]| value(ctx, ctx.construct_builtin(B::Multiply, es)?);
    let same = |a, b| same_rational_function(ctx, a, b);
    if !same(mul(&[arg, at(v)?])?, at(u)?)? {
        return Ok(Level::Failed);
    }
    // Dt = (h/k)t for an exponential, h/k for a logarithm.
    let k = v.multiply(if exp { v } else { u }, run)?;
    let left = mul(&[f, at(d)?])?;
    let obstruction = match extra {
        [b] if exp && v.degree() == Some(0) => {
            let m = h
                .multiply(d, run)?
                .subtract(&k.multiply(&d.derivative(run)?, run)?, run)?;
            let r = a
                .multiply(d, run)?
                .multiply(&k, run)?
                .subtract(&m.multiply(b, run)?, run)?
                .subtract(
                    &d.multiply(&b.derivative(run)?, run)?.multiply(&k, run)?,
                    run,
                )?;
            !r.is_zero() && r.degree() < m.degree() && same(left, mul(&[t, at(a)?])?)?
        }
        [] if !exp => {
            // A/D = w' + c Dt is necessary. Since A/D and Dt are
            // proper with at most simple poles, w' would have to vanish.
            a.degree() < d.degree()
                && squarefree(ctx, d)?
                && !wronskian(ctx, &a.multiply(&k, run)?, &d.multiply(&h, run)?)?.is_zero()
                && same(left, mul(&[t, at(a)?])?)?
        }
        [p, q] if !q.is_zero() => {
            // f=(A/D)/(t-p/q). Log derivatives at a normal prime
            // have constant residues; a rational derivative cannot
            // contribute a simple pole without a higher pole.
            let q2 = q.multiply(q, run)?;
            let dt = if exp { p.multiply(q, run)? } else { q2.clone() };
            let delta = h
                .multiply(&dt, run)?
                .subtract(&k.multiply(&wronskian(ctx, p, q)?, run)?, run)?;
            let n = a.multiply(&k, run)?.multiply(&q2, run)?;
            let den = d.multiply(&delta, run)?;
            let minus = ctx.integer(verin_kernel::Integer::from_i64(-1))?;
            let factor =
                ctx.construct_builtin(B::Add, &[mul(&[t, at(q)?])?, mul(&[minus, at(p)?])?])?;
            !den.is_zero()
                && !wronskian(ctx, &n, &den)?.is_zero()
                && same(mul(&[left, factor])?, at(&a.multiply(q, run)?)?)?
        }
        _ => false,
    };
    Ok(if obstruction {
        // A Rust obstruction is not an extracted Liouville proof.
        Level::Inconclusive
    } else {
        Level::Failed
    })
}
