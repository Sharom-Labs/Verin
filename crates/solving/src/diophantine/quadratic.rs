//! Binary quadratics: finite definite conics and Pell equations of norm ±1.
//! Indefinite forms outside the Pell unit case are left unevaluated.

use verin_kernel::{Ctx, Error, Expr, Integer};

use crate::{
    build,
    operation::Solver,
    polynomial::Polynomial,
    value::{self, Case},
};

/// Bounded direct enumeration for definite conics. For Pell we separately
/// bound the continued-fraction work and the size of the fundamental unit.
const MAX_COEFFICIENT: i64 = 1 << 24;
const MAX_SLICES: i128 = 8192;

pub(in crate::diophantine) fn solve(
    solver: &Solver<'_, '_>,
    form: Expr,
    p: &Polynomial,
    xs: [Expr; 2],
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    if p.total_degree() != 2 {
        return Ok(None);
    }
    let mut coefficients = [0; 6];
    for (powers, dest) in [[2, 0], [1, 1], [0, 2], [1, 0], [0, 1], [0, 0]]
        .iter()
        .zip(&mut coefficients)
    {
        let Some(q) = build::rational_value(ctx, p.coefficient(ctx, powers)?)? else {
            return Ok(None);
        };
        let Some(n) = q.numerator().to_i64() else {
            return Ok(None);
        };
        if !q.is_integer() || n.unsigned_abs() > MAX_COEFFICIENT as u64 {
            return Ok(None);
        }
        *dest = n;
    }
    let [a, b, c, d, e, f] = coefficients;
    let set = if 4 * a * c > b * b {
        definite(ctx, form, xs, coefficients)?
    } else if b == 0 && d == 0 && e == 0 && a != 0 && c != 0 {
        // Normalize with either coordinate as the leading square.
        let mut result = None;
        for (a, c, flipped) in [(a, c, false), (c, a, true)] {
            if c % a == 0 && f % a == 0 && -c / a > 0 && (f / a).abs() == 1 {
                result = pell(solver, form, xs, (-c / a) as u64, -f / a, flipped)?;
                break;
            }
        }
        result
    } else {
        None
    };
    set.map(|s| value::always(ctx, s)).transpose()
}

/// Bounds over y come from requiring the discriminant in x to be ≥ 0.
/// Then only integer roots of the corresponding quadratic in x qualify.
fn definite(
    ctx: &Ctx<'_>,
    form: Expr,
    xs: [Expr; 2],
    coefficients: [i64; 6],
) -> Result<Option<Expr>, Error> {
    let [a, b, c, d, e, f] = if coefficients[0] < 0 {
        coefficients.map(|n| -i128::from(n))
    } else {
        coefficients.map(i128::from)
    };
    let k = 4 * a * c - b * b;
    let l = 4 * a * e - 2 * b * d;
    let m = 4 * a * f - d * d;
    let discriminant = l * l - 4 * k * m;
    if discriminant < 0 {
        return Ok(Some(value::empty_set(ctx)?));
    }
    let radius = (discriminant as u128).isqrt() as i128;
    let low = -((radius + l).div_euclid(2 * k));
    let high = (radius - l).div_euclid(2 * k);
    if high - low >= MAX_SLICES {
        return Ok(None);
    }
    let mut elements = Vec::new();
    for y in low..=high {
        ctx.check()?;
        let b_at_y = b * y + d;
        let discriminant = -(k * y * y + l * y + m);
        if discriminant < 0 {
            continue;
        }
        let root = (discriminant as u128).isqrt() as i128;
        if root * root != discriminant {
            continue;
        }
        for signed_root in [root, -root]
            .into_iter()
            .take(if root == 0 { 1 } else { 2 })
        {
            let numerator = signed_root - b_at_y;
            if numerator % (2 * a) != 0 {
                continue;
            }
            let x = numerator / (2 * a);
            let values = [
                ctx.integer(Integer::from_i128(x))?,
                ctx.integer(Integer::from_i128(y))?,
            ];
            if !verifies(ctx, form, xs, values)? {
                return Ok(None);
            }
            elements.push(value::element(ctx, &values)?);
        }
    }
    Ok(Some(value::finite_set(ctx, &elements)?))
}

/// A cycle of the continued fraction for √D ends at its first convergent of
/// norm ±1. The least positive norm-one unit is that unit if its norm is
/// +1, or its square otherwise. The positive units of norm +1 are all its
/// integer powers; if norm −1 exists, its solutions form the other coset.
fn fundamental(ctx: &Ctx<'_>, d: u64) -> Result<Option<(Integer, Integer, i64)>, Error> {
    let run = ctx.run();
    let a0 = d.isqrt();
    let (mut m, mut q, mut a) = (0, 1, a0);
    let (mut p0, mut p1) = (Integer::ZERO, Integer::ONE);
    let (mut q0, mut q1) = (Integer::ONE, Integer::ZERO);
    for period in 1..=2048 {
        ctx.check()?;
        let coefficient = Integer::from_u64(a);
        (p0, p1) = (p1.clone(), coefficient.multiply(&p1, run)?.add(&p0));
        (q0, q1) = (q1.clone(), coefficient.multiply(&q1, run)?.add(&q0));
        if p1.bit_length() > 4096 {
            return Ok(None);
        }
        m = q * a - m;
        q = (d - m * m) / q;
        if q == 1 {
            let norm = if period % 2 == 1 { -1 } else { 1 };
            let exact = p1.multiply(&p1, run)?.subtract(
                &q1.multiply(&q1, run)?
                    .multiply(&Integer::from_u64(d), run)?,
            );
            return Ok((exact == Integer::from_i64(norm)).then_some((p1, q1, norm)));
        }
        a = (a0 + m) / q;
    }
    Ok(None)
}

fn pell(
    solver: &Solver<'_, '_>,
    form: Expr,
    xs: [Expr; 2],
    d: u64,
    norm: i64,
    flipped: bool,
) -> Result<Option<Expr>, Error> {
    let ctx = solver.ctx;
    if d.isqrt().pow(2) == d {
        return Ok(None);
    }
    let Some((p, q, first_norm)) = fundamental(ctx, d)? else {
        return Ok(None);
    };
    if first_norm == 1 && norm == -1 {
        return Ok(Some(value::empty_set(ctx)?));
    }
    let root = ctx.power(
        ctx.integer(Integer::from_u64(d))?,
        build::divide(ctx, build::integer(ctx, 1)?, build::integer(ctx, 2)?)?,
    )?;
    let unit = ctx.add(ctx.integer(p)?, ctx.multiply(ctx.integer(q)?, root)?)?;
    let step = if first_norm == -1 {
        ctx.power(unit, build::integer(ctx, 2)?)?
    } else {
        unit
    };
    // Verify by substitution with an arbitrary nonzero unit value before
    // installing its parametrization. This checks the exact norm identity
    // for every member, not for a sample of exponents.
    let positive = build::call(ctx, "PositiveReals", &[])?;
    let formal = ctx.fresh_symbol(
        u32::MAX - 64,
        verin_kernel::SymbolOptions {
            domain: Some(positive),
            ..Default::default()
        },
    )?;
    let coordinates = pell_coordinates(ctx, formal, root, norm, flipped)?;
    if !verifies(ctx, form, xs, coordinates)? {
        return Ok(None);
    }
    let integers = build::call(ctx, "Integers", &[])?;
    let n = solver.integer_parameter(integers)?;
    let power = ctx.power(step, n)?;
    let w = if norm == -1 {
        ctx.multiply(unit, power)?
    } else {
        power
    };
    let mut parts = Vec::new();
    for w in [w, build::negate(ctx, w)?] {
        let coords = pell_coordinates(ctx, w, root, norm, flipped)?;
        parts.push(value::image_set(ctx, value::element(ctx, &coords)?, &[n])?);
    }
    Ok(Some(value::union(ctx, &parts)?))
}

fn pell_coordinates(
    ctx: &Ctx<'_>,
    unit: Expr,
    root: Expr,
    norm: i64,
    flipped: bool,
) -> Result<[Expr; 2], Error> {
    let conjugate = build::divide(ctx, build::integer(ctx, norm)?, unit)?;
    let two = build::integer(ctx, 2)?;
    let x = build::divide(ctx, ctx.add(unit, conjugate)?, two)?;
    let y = build::divide(
        ctx,
        build::subtract(ctx, unit, conjugate)?,
        ctx.multiply(two, root)?,
    )?;
    Ok(if flipped { [y, x] } else { [x, y] })
}

fn verifies(ctx: &Ctx<'_>, form: Expr, xs: [Expr; 2], values: [Expr; 2]) -> Result<bool, Error> {
    let Some(at) = build::substitute(ctx, form, &[(xs[0], values[0]), (xs[1], values[1])])? else {
        return Ok(false);
    };
    if matches!(ctx.view(at)?, verin_kernel::NodeView::Guarded { .. }) {
        return Ok(false);
    }
    build::is_zero(ctx, build::expand(ctx, at)?)
}
