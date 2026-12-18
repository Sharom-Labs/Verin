//! Untrusted fraction-free search. All returned witnesses are replayed in
//! the extracted sparse ring; no Euclidean or pseudodivision property of
//! this search is required for the verdict.

use verin_kernel::{Ctx, Error};
use verin_polynomials::PolynomialError;

use super::arithmetic::Polynomial as Poly;
use super::identity::CertificatePolynomials;
use crate::core::{gaussian::Gaussian, identity::GaussianPolynomial as Pair, structure};

struct Row {
    value: Poly,
    left: Poly,
    right: Poly,
}

fn difference(
    ctx: &Ctx<'_>,
    m: &Poly,
    p: &Poly,
    n: &Poly,
    q: &Poly,
) -> Result<Option<Poly>, Error> {
    let (Some(x), Some(y)) = (m.multiply(p, ctx)?, n.multiply(q, ctx)?) else {
        return Ok(None);
    };
    Ok(Some(x.add(&y.negate(), ctx)?))
}

fn reduce(
    ctx: &Ctx<'_>,
    a: &Row,
    b: &Row,
    axis: usize,
    m: usize,
    n: usize,
) -> Result<Option<Row>, Error> {
    let leading = b.value.leading_in(axis, n);
    let shifted = a.value.leading_in(axis, m).shift(axis, (m - n) as u32);
    let (Some(value), Some(left), Some(right)) = (
        difference(ctx, &leading, &a.value, &shifted, &b.value)?,
        difference(ctx, &leading, &a.left, &shifted, &b.left)?,
        difference(ctx, &leading, &a.right, &shifted, &b.right)?,
    ) else {
        return Ok(None);
    };
    Ok(Some(Row { value, left, right }))
}

fn search(
    ctx: &Ctx<'_>,
    width: usize,
    p: &Poly,
    q: &Poly,
    axis: usize,
) -> Result<Option<Row>, Error> {
    let one = Poly::constant(width, Gaussian::ONE);
    let zero = Poly::constant(width, Gaussian::ZERO);
    let mut a = Row {
        value: p.clone(),
        left: one.clone(),
        right: zero.clone(),
    };
    let mut b = Row {
        value: q.clone(),
        left: zero,
        right: one,
    };
    for _ in 0..32 {
        ctx.check()?;
        let (m, n) = (a.value.degree_in(axis), b.value.degree_in(axis));
        if m == Some(0) {
            return Ok(Some(a));
        }
        if n == Some(0) {
            return Ok(Some(b));
        }
        if m < n {
            std::mem::swap(&mut a, &mut b);
            continue;
        }
        let (Some(m), Some(n)) = (m, n) else {
            return Ok(None);
        };
        let Some(next) = reduce(ctx, &a, &b, axis, m, n)? else {
            return Ok(None);
        };
        a = next;
    }
    Ok(None)
}

fn replay(result: Result<bool, PolynomialError>) -> Result<bool, Error> {
    match result {
        Ok(value) => Ok(value),
        Err(PolynomialError::Interrupted(error)) => Err(error.into()),
        Err(_) => Ok(false),
    }
}

/// Replay a supplied unit-ideal witness (including the constant fast path).
fn unit(
    ctx: &Ctx<'_>,
    ring: &CertificatePolynomials,
    p: &Pair,
    q: &Pair,
    a: &Poly,
    b: &Poly,
) -> Result<bool, Error> {
    let (Some(a), Some(b)) = (ring.pack(ctx, a)?, ring.pack(ctx, b)?) else {
        return Ok(false);
    };
    use crate::core::reading::ReadingAlgebra;
    replay(structure::bezout(
        p,
        q,
        &a,
        &b,
        &ring.constant(Gaussian::ONE),
        ctx.run(),
    ))
}

pub(super) fn relative(ctx: &Ctx<'_>, width: usize, p: &Poly, q: &Poly) -> Result<bool, Error> {
    let ring = CertificatePolynomials(width);
    let (Some(pp), Some(qq)) = (ring.pack(ctx, p)?, ring.pack(ctx, q)?) else {
        return Ok(false);
    };
    let zero = Poly::constant(width, Gaussian::ZERO);
    for (x, first) in [(p, true), (q, false)] {
        if let Some(c) = x.constant_value().filter(|c| !c.is_zero()) {
            let inverse = Poly::constant(width, Gaussian::ONE.divide(&c, ctx.run())?);
            return if first {
                unit(ctx, &ring, &pp, &qq, &inverse, &zero)
            } else {
                unit(ctx, &ring, &pp, &qq, &zero, &inverse)
            };
        }
    }
    if width == 0 {
        return Ok(false);
    }
    for axis in 0..width {
        if !local(ctx, &ring, p, q, &pp, &qq, axis)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn local(
    ctx: &Ctx<'_>,
    ring: &CertificatePolynomials,
    p: &Poly,
    q: &Poly,
    pp: &Pair,
    qq: &Pair,
    axis: usize,
) -> Result<bool, Error> {
    let Some(row) = search(ctx, ring.0, p, q, axis)? else {
        return Ok(false);
    };
    if let Some(c) = row.value.constant_value().filter(|c| !c.is_zero()) {
        let inv = Gaussian::ONE.divide(&c, ctx.run())?;
        return unit(
            ctx,
            ring,
            pp,
            qq,
            &row.left.scale(&inv, ctx)?,
            &row.right.scale(&inv, ctx)?,
        );
    }
    let (Some(a), Some(b)) = (ring.pack(ctx, &row.left)?, ring.pack(ctx, &row.right)?) else {
        return Ok(false);
    };
    replay(structure::local_bezout(pp, qq, &a, &b, axis, ctx.run()))
}

pub(super) fn square_free(ctx: &Ctx<'_>, width: usize, p: &Poly) -> Result<bool, Error> {
    if p.is_zero() {
        return Ok(false);
    }
    let ring = CertificatePolynomials(width);
    let Some(pp) = ring.pack(ctx, p)? else {
        return Ok(false);
    };
    for axis in 0..width {
        let d = p.derivative_in(axis, ctx)?;
        let Some(dd) = ring.pack(ctx, &d)? else {
            return Ok(false);
        };
        if !replay(structure::partial(&pp, &dd, axis, ctx.run()))?
            || !local(ctx, &ring, p, &d, &pp, &dd, axis)?
        {
            return Ok(false);
        }
    }
    Ok(true)
}
