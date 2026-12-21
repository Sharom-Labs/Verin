//! Rational subfield factors of a small homogeneous polynomial. Split the
//! coefficients into their rational coordinates and take their common
//! polynomial divisor. A uniform imaginary scale can be stripped and then
//! restored along with the second homogeneous variable, without division.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, IdMap, NodeView, Rational};
use verin_polynomials::{PolynomialError, RationalPolynomial as Poly};

use crate::rewrite::{
    arguments_of, factor_slice, half, integer, power_parts, product, small_integer, sum,
};

pub(super) fn factor(ctx: &Ctx<'_>, terms: &[Expr]) -> Result<Option<Expr>, Error> {
    if !(6..=17).contains(&terms.len()) {
        return Ok(None);
    }
    let mut leading: Option<(i64, Expr)> = None;
    for &term in terms {
        if let (x, Some(n)) = power_parts(ctx, term)?
            && matches!(ctx.view(x)?, NodeView::Symbol(_))
            && let Some(d @ 6..=16) = small_integer(ctx, n)?
            && leading.is_none_or(|(k, _)| d > k)
        {
            leading = Some((d, x));
        }
    }
    let Some((degree, x)) = leading else {
        return Ok(None);
    };
    if !ctx.facts(x)?.is_finite_scalar() {
        return Ok(None);
    }
    let mut scale = None;
    for &term in terms {
        for &factor in factor_slice(ctx, &term)? {
            let (b, n) = power_parts(ctx, factor)?;
            if b != x
                && n.is_some()
                && matches!(ctx.view(b)?, NodeView::Call { arguments: [], .. })
                && ctx.facts(b)?.is_finite_scalar()
            {
                scale = Some(b);
                break;
            }
        }
        if scale.is_some() {
            break;
        }
    }
    let Some(y) = scale else { return Ok(None) };
    let i = ctx.power(integer(ctx, -1)?, half(ctx)?)?;
    let one = integer(ctx, 1)?;
    let mut rows = Vec::with_capacity(terms.len());
    let mut twisted = false;
    for &term in terms {
        let (mut xp, mut yp, mut imaginary) = (0, 0, false);
        let mut coefficient = Vec::new();
        for &factor in factor_slice(ctx, &term)? {
            let (b, n) = power_parts(ctx, factor)?;
            if b == x || b == y {
                let k = if let Some(n) = n {
                    small_integer(ctx, n)?
                } else {
                    Some(1)
                };
                let Some(k) = k.filter(|k| (1..=degree).contains(k)) else {
                    return Ok(None);
                };
                if b == x {
                    xp += k;
                } else {
                    yp += k;
                }
            } else if factor == i {
                imaginary = true;
            } else {
                coefficient.push(factor);
            }
        }
        if xp + yp != degree {
            return Ok(None);
        }
        twisted |= imaginary;
        rows.push((xp as usize, yp, imaginary, coefficient));
    }
    let mut coordinates: IdMap<Expr, Vec<Rational>> = IdMap::default();
    for (xp, yp, imaginary, coefficient) in rows {
        if twisted && imaginary != (yp % 2 != 0) {
            return Ok(None);
        }
        let mut c = Rational::ONE;
        let mut tail = None;
        for e in coefficient {
            if let Some(q) = literal(ctx, e)? {
                c = c.multiply(&q, ctx.run())?;
            } else if tail.replace(e).is_some() {
                return Ok(None);
            }
        }
        if twisted && yp % 4 >= 2 {
            c = c.negate();
        }
        let tail = tail.unwrap_or(one);
        let pieces = arguments_of(ctx, tail, B::Add.id())?.unwrap_or(std::slice::from_ref(&tail));
        if pieces.len() > 6 {
            return Ok(None);
        }
        for &piece in pieces {
            let mut q = c.clone();
            let mut atom = None;
            for &part in factor_slice(ctx, &piece)? {
                if let Some(r) = literal(ctx, part)? {
                    q = q.multiply(&r, ctx.run())?;
                } else if !ctx.facts(part)?.is_finite_scalar() || atom.replace(part).is_some() {
                    return Ok(None);
                }
            }
            let key = atom.unwrap_or(one);
            // The coordinate atoms here must be constant in both variables.
            // Only rational surds are allowed; they do not carry hidden poles.
            if key != one {
                let (base, exp) = power_parts(ctx, key)?;
                if exp != Some(half(ctx)?) || !literal(ctx, base)?.is_some_and(|z| z.signum() > 0) {
                    return Ok(None);
                }
            }
            let entry = coordinates
                .entry(key)
                .or_insert_with(|| vec![Rational::ZERO; degree as usize + 1]);
            entry[xp] = entry[xp].add(&q, ctx.run())?;
        }
    }
    let mut pieces: Vec<_> = coordinates
        .into_iter()
        .map(|(k, v)| (k, Poly::new(v)))
        .filter(|(_, p)| !p.is_zero())
        .collect();
    pieces.sort_by(|(a, _), (b, _)| ctx.compare(*a, *b));
    if pieces.len() < 2 {
        return Ok(None);
    }
    let mut gcd = pieces[0].1.clone();
    for (_, next) in &pieces[1..] {
        gcd = gcd.gcd(next, ctx.run()).map_err(translate)?.0;
        if gcd.degree().unwrap_or(0) == 0 {
            return Ok(None);
        }
    }
    let d = gcd.degree().unwrap_or(0) as i64;
    if !(1..degree).contains(&d) {
        return Ok(None);
    }
    let build = |pieces: &[(Expr, Poly)], degree: i64| -> Result<Expr, Error> {
        let mut out = Vec::new();
        for k in 0..=degree as usize {
            let l = degree - k as i64;
            let coeff = pieces
                .iter()
                .filter_map(|(atom, p)| {
                    p.coefficients()
                        .get(k)
                        .filter(|q| !q.is_zero())
                        .map(|q| (*atom, q))
                })
                .map(|(atom, q)| {
                    let c = if twisted && l % 4 >= 2 {
                        q.negate()
                    } else {
                        q.clone()
                    };
                    ctx.multiply(atom, ctx.rational(c)?)
                })
                .collect::<Result<Vec<_>, _>>()?;
            if coeff.is_empty() {
                continue;
            }
            let mut factors = vec![
                sum(ctx, &coeff)?,
                ctx.power(x, integer(ctx, k as i64)?)?,
                ctx.power(y, integer(ctx, l)?)?,
            ];
            if twisted && l % 2 != 0 {
                factors.push(i);
            }
            out.push(product(ctx, &factors)?);
        }
        sum(ctx, &out)
    };
    let (left_scale, primitive) = gcd
        .content_and_primitive_part(ctx.run())
        .map_err(translate)?;
    let divisor = build(&[(one, Poly::from_integer_polynomial(&primitive))], d)?;
    for (_, p) in &mut pieces {
        *p = p.divide_exact(&gcd, ctx.run()).map_err(translate)?;
    }
    // Take content across coordinates, not separately: otherwise different
    // denominators reappear in each homogeneous coefficient.
    let all = Poly::new(
        pieces
            .iter()
            .flat_map(|(_, p)| p.coefficients().iter().cloned())
            .collect(),
    );
    let (right_scale, _) = all
        .content_and_primitive_part(ctx.run())
        .map_err(translate)?;
    let inverse = right_scale.reciprocal()?;
    for (_, p) in &mut pieces {
        *p = p.scale(&inverse, ctx.run())?;
    }
    product(
        ctx,
        &[
            ctx.rational(left_scale.multiply(&right_scale, ctx.run())?)?,
            divisor,
            build(&pieces, degree - d)?,
        ],
    )
    .map(Some)
}

fn literal(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
        NodeView::Rational(q) => Some(q.clone()),
        _ => None,
    })
}

fn translate(e: PolynomialError) -> Error {
    match e {
        PolynomialError::Interrupted(i) => i.into(),
        e => Error::new(ErrorKind::Internal, e.to_string()),
    }
}
