//! Liouville's theorem for a transcendental exponential t=exp(p),
//! p nonconstant polynomial, forces the coefficient of t to come from
//! D(yt), y rational: logarithmic derivatives are bounded at t=infinity.
//! For y'+p'y=a/d, d clears every finite pole of y. Verify a witness b
//! leaving a nonzero remainder of degree < deg(p'd); the image of any
//! nonzero correction to b has degree at least deg(p'd). This checker
//! uses neither the integrator's field representation nor its solver.
use super::super::polynomial::same_rational_function;
use cedar_kernel::{
    BuiltinFunction as B, Certificate, Ctx, Error, EvidenceLevel as Level, Expr, NodeView, Rational,
};
use cedar_polynomials::RationalPolynomial as Poly;

pub(crate) const KIND: &str = "not_elementary";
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
    let mut terms = vec![];
    for (n, c) in p.coefficients().iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let coefficient = ctx.rational(c.clone())?;
        let power = ctx.power(x, ctx.integer(cedar_kernel::Integer::from_i64(n as i64))?)?;
        terms.push(ctx.construct_builtin(B::Multiply, &[coefficient, power])?);
    }
    ctx.construct_builtin(B::Add, &terms)
}
pub(crate) fn check(ctx: &Ctx<'_>, cert: &Certificate) -> Result<Level, Error> {
    let &[f, x, u, p, a, d, b] = cert.payload.as_slice() else {
        return Ok(Level::Failed);
    };
    if !matches!(ctx.view(x)?, NodeView::Symbol(_))
        || ctx.construct_builtin(B::Tuple, &[f, x])? != cert.claim
        || !cert.cites.is_empty()
    {
        return Ok(Level::Failed);
    }
    let (Some(p), Some(a), Some(d), Some(b)) = (
        polynomial(ctx, p)?,
        polynomial(ctx, a)?,
        polynomial(ctx, d)?,
        polynomial(ctx, b)?,
    ) else {
        return Ok(Level::Failed);
    };
    let run = ctx.run();
    let h = p.derivative(run)?;
    if h.is_zero() || d.is_zero() || a.is_zero() {
        return Ok(Level::Failed);
    }
    let m = h.multiply(&d, run)?.subtract(&d.derivative(run)?, run)?;
    let r = a
        .multiply(&d, run)?
        .subtract(&m.multiply(&b, run)?, run)?
        .subtract(&d.multiply(&b.derivative(run)?, run)?, run)?;
    if r.is_zero() || r.degree() >= m.degree() {
        return Ok(Level::Failed);
    }
    if !same_rational_function(ctx, u, expression(ctx, x, &p)?)? {
        return Ok(Level::Failed);
    }
    let t = ctx.construct_builtin(B::Exp, &[u])?;
    let left = ctx.construct_builtin(B::Multiply, &[f, expression(ctx, x, &d)?])?;
    let left = match ctx.view(left)? {
        NodeView::Guarded { value, .. } => value,
        _ => left,
    };
    let right = ctx.construct_builtin(B::Multiply, &[t, expression(ctx, x, &a)?])?;
    Ok(if same_rational_function(ctx, left, right)? {
        Level::CedarProved
    } else {
        Level::Failed
    })
}
