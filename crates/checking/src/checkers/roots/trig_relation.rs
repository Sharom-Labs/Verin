//! Annihilating relations for bounded rational multiples of π.

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FunctionId, NodeView};
use verin_polynomials::IntegerPolynomial as Poly;

use super::reading::number;

const MAX_ORDER: i64 = 16;

/// Read the exact angle, without opening a general expression or inferring
/// a rational phase from an enclosure.
fn multiple(ctx: &Ctx<'_>, angle: Expr) -> Result<Option<Rational>, Error> {
    let Some(pi) = ctx.registry().function("pi") else {
        return Ok(None);
    };
    let is_pi = |e| {
        Ok::<_, Error>(
            matches!(ctx.view(e)?, NodeView::Call { function, arguments: [] } if function == pi),
        )
    };
    if is_pi(angle)? {
        return Ok(Some(Rational::ONE));
    }
    if let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(angle)?
        && function == B::Multiply.id()
    {
        if is_pi(*b)? {
            return number(ctx, *a);
        }
        if is_pi(*a)? {
            return number(ctx, *b);
        }
    }
    Ok(None)
}

fn phase(ctx: &Ctx<'_>, f: FunctionId, angle: Expr) -> Result<Option<(i64, i64)>, Error> {
    let Some(mut q) = multiple(ctx, angle)? else {
        return Ok(None);
    };
    if f == B::Sin.id() {
        let half = Rational::new(Integer::ONE, Integer::from_i64(2), ctx.run())?;
        q = half.subtract(&q, ctx.run())?;
    }
    let (Some(m), Some(n)) = (q.numerator().to_i64(), q.denominator().to_i64()) else {
        return Ok(None);
    };
    Ok((n <= MAX_ORDER && !(f == B::Tan.id() && n == 2)).then_some((m, n)))
}

/// The same key means the same value, not merely the same annihilator.
/// Sine has already been shifted into cosine, which is even and 2π-periodic.
pub(super) fn key(
    ctx: &Ctx<'_>,
    f: FunctionId,
    angle: Expr,
) -> Result<Option<(bool, i64, i64)>, Error> {
    Ok(phase(ctx, f, angle)?.map(|(m, n)| {
        if f == B::Tan.id() {
            (true, m.rem_euclid(n), n)
        } else {
            let m = m.rem_euclid(2 * n);
            (false, m.min(2 * n - m), n)
        }
    }))
}

pub(super) fn eligible(ctx: &Ctx<'_>, f: FunctionId, angle: Expr) -> Result<bool, Error> {
    Ok(phase(ctx, f, angle)?.is_some())
}

pub(super) fn polynomial(ctx: &Ctx<'_>, f: FunctionId, angle: Expr) -> Result<Option<Poly>, Error> {
    let Some((m, n)) = phase(ctx, f, angle)? else {
        return Ok(None);
    };
    if f == B::Tan.id() {
        return Ok(Some(tangent(ctx, n)?));
    }
    // T_n(cos θ) = cos(nθ) = (-1)^m. Sine was read as cosine
    // of the complementary angle, not by a separate special-value table.
    let mut previous = Poly::from_i64s(&[1]);
    let mut current = Poly::from_i64s(&[0, 1]);
    for _ in 1..n {
        ctx.check()?;
        let twice_x = current.shift(1).scale(&Integer::from_i64(2), ctx.run())?;
        (previous, current) = (current, twice_x.subtract(&previous));
    }
    Ok(Some(current.subtract(&Poly::from_i64s(&[if m % 2 == 0 {
        1
    } else {
        -1
    }]))))
}

fn tangent(ctx: &Ctx<'_>, n: i64) -> Result<Poly, Error> {
    let run = ctx.run();
    let mut primitive = Vec::<(i64, Poly)>::new();
    for d in (1..=n).filter(|d| n % d == 0) {
        // For t = tan(kπ/d), (1+it)^d is real. Its imaginary part
        // has one simple root per finite residue k modulo d: there are
        // d of them for odd d and d−1 for even d, equal to its degree.
        let mut coefficients = vec![0; d as usize + 1];
        let mut choose = 1;
        for j in 1..=d {
            choose = choose * (d - j + 1) / j;
            if j % 2 != 0 {
                coefficients[j as usize] = if j % 4 == 1 { choose } else { -choose };
            }
        }
        let mut p = Poly::from_i64s(&coefficients).primitive_part(run)?;
        // The roots partition by the reduced denominator of k/d.
        // Only the factor for the actual denominator is needed.
        for (_, factor) in primitive.iter().filter(|(e, _)| d % e == 0) {
            p = p.divide_exact(factor, run).map_err(super::internal)?;
        }
        if d == n {
            return Ok(p);
        }
        primitive.push((d, p));
    }
    unreachable!("a positive denominator divides itself")
}
