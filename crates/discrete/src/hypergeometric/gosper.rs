//! Gosper's algorithm, restricted to shift ratios split into rational linear
//! factors and with explicit degree and dispersion budgets.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, NodeView, Rational, StandardDomain, Truth,
};
use verin_polynomials::RationalPolynomial as Poly;

use super::term::{MAX_DEGREE, Term, integer, linear};
use crate::{binder, div, int, sub, truth};

pub(super) struct Answer {
    pub value: Expr,
    pub witness: Expr,
    pub solution: Expr,
}

struct Normal {
    a: Poly,
    b_previous: Poly,
    c_extra: Poly,
    roots: Vec<Rational>,
}

fn shift(ctx: &Ctx<'_>, poly: &Poly, offset: i64) -> Result<Poly, Error> {
    let x = Poly::new(vec![integer(offset), Rational::ONE]);
    let mut out = Poly::zero();
    for coef in poly.coefficients().iter().rev() {
        out = out
            .multiply(&x, ctx.run())?
            .add(&Poly::constant(coef.clone()), ctx.run())?;
    }
    Ok(out)
}

fn product(ctx: &Ctx<'_>, roots: &[Rational], scale: Rational) -> Result<Poly, Error> {
    let mut p = Poly::constant(scale);
    for root in roots {
        p = p.multiply(&linear(root), ctx.run())?;
    }
    Ok(p)
}

fn normal(
    ctx: &Ctx<'_>,
    mut a: Vec<Rational>,
    mut b: Vec<Rational>,
    scale: Rational,
) -> Result<Option<Normal>, Error> {
    let mut roots = Vec::new();
    loop {
        ctx.check()?;
        let mut candidate = None;
        for (i, x) in a.iter().enumerate() {
            for (j, y) in b.iter().enumerate() {
                let delta = y.subtract(x, ctx.run())?;
                if delta.signum() < 0 || !delta.is_integer() {
                    continue;
                }
                let Some(h) = delta
                    .numerator()
                    .to_i64()
                    .filter(|h| *h <= MAX_DEGREE as i64)
                else {
                    return Ok(None);
                };
                if candidate.is_none_or(|(_, _, old)| h < old) {
                    candidate = Some((i, j, h));
                }
            }
        }
        let Some((i, j, h)) = candidate else { break };
        if roots.len() + h as usize > MAX_DEGREE {
            return Ok(None);
        }
        let x = a.swap_remove(i);
        let _ = b.swap_remove(j);
        // (k-x)/(k-x-h) = C(k+1)/C(k) for C with roots x+1,...,x+h.
        for step in 1..=h {
            roots.push(x.add(&integer(step), ctx.run())?);
        }
    }
    Ok(Some(Normal {
        a: product(ctx, &a, scale)?,
        b_previous: shift(ctx, &product(ctx, &b, Rational::ONE)?, -1)?,
        c_extra: product(ctx, &roots, Rational::ONE)?,
        roots,
    }))
}

fn degree_bound(ctx: &Ctx<'_>, a: &Poly, b: &Poly, c: &Poly) -> Result<Option<usize>, Error> {
    let (Some(a_degree), Some(b_degree), Some(c_degree)) = (a.degree(), b.degree(), c.degree())
    else {
        return Ok(None);
    };
    let h = a_degree.max(b_degree);
    if a_degree != b_degree || a.leading_coefficient() != b.leading_coefficient() {
        return Ok(c_degree.checked_sub(h));
    }
    let difference = if h == 0 {
        Rational::ZERO
    } else {
        b.coefficient(h - 1)
            .subtract(&a.coefficient(h - 1), ctx.run())?
    };
    let singular = difference.divide(&a.leading_coefficient(), ctx.run())?;
    let singular = singular
        .is_integer()
        .then(|| singular.numerator().to_i64())
        .flatten()
        .and_then(|d| usize::try_from(d).ok());
    Ok(c_degree
        .checked_add(1)
        .and_then(|d| d.checked_sub(h))
        .max(singular))
}

fn solve(ctx: &Ctx<'_>, a: &Poly, b: &Poly, c: &Poly) -> Result<Option<Poly>, Error> {
    let Some(d) = degree_bound(ctx, a, b, c)?.filter(|d| *d <= MAX_DEGREE) else {
        return Ok(None);
    };
    let cols = d + 1;
    let rows =
        (a.degree().unwrap_or(0).max(b.degree().unwrap_or(0)) + d + 1).max(c.coefficients().len());
    let mut matrix = vec![vec![Rational::ZERO; cols + 1]; rows];
    let run = ctx.run();
    let mut previous = Poly::constant(Rational::ONE);
    let next = Poly::new(vec![Rational::ONE, Rational::ONE]);
    for col in 0..cols {
        let left = a.multiply(&previous, run)?;
        previous = previous.multiply(&next, run)?;
        for (i, row) in matrix.iter_mut().enumerate() {
            let right = i
                .checked_sub(col)
                .map_or(Rational::ZERO, |k| b.coefficient(k));
            row[col] = left.coefficient(i).subtract(&right, run)?;
            row[cols] = c.coefficient(i);
        }
    }
    let mut pivots = Vec::new();
    for col in 0..cols {
        ctx.check()?;
        let index = pivots.len();
        let Some(pivot) = (index..rows).find(|&i| !matrix[i][col].is_zero()) else {
            continue;
        };
        matrix.swap(index, pivot);
        let inv = matrix[index][col].reciprocal()?;
        for value in &mut matrix[index][col..] {
            *value = value.multiply(&inv, run)?;
        }
        let (above, below) = matrix.split_at_mut(index + 1);
        let rhs = &above[index];
        for row in below {
            let scale = row[col].clone();
            if scale.is_zero() {
                continue;
            }
            for (x, y) in row[col..].iter_mut().zip(&rhs[col..]) {
                *x = x.subtract(&scale.multiply(y, run)?, run)?;
            }
        }
        pivots.push(col);
    }
    if matrix[pivots.len()..]
        .iter()
        .any(|row| !row[cols].is_zero())
    {
        return Ok(None);
    }
    let mut result = vec![Rational::ZERO; cols];
    for (row, col) in pivots.into_iter().enumerate().rev() {
        let mut value = matrix[row][cols].clone();
        for (coef, sol) in matrix[row][col + 1..cols].iter().zip(&result[col + 1..]) {
            value = value.subtract(&coef.multiply(sol, run)?, run)?;
        }
        result[col] = value;
    }
    Ok(Some(Poly::new(result)))
}

fn expression(ctx: &Ctx<'_>, p: &Poly) -> Result<Expr, Error> {
    let k = ctx.slot(0)?;
    let mut value = int(ctx, 0)?;
    for coef in p.coefficients().iter().rev() {
        value = ctx.add(ctx.multiply(value, k)?, ctx.rational(coef.clone())?)?;
    }
    Ok(value)
}

fn proved(ctx: &Ctx<'_>, op: B, a: Expr, b: Expr) -> Result<bool, Error> {
    Ok(truth(ctx, ctx.construct_builtin(op, &[a, b])?)? == Truth::True)
}

pub(super) fn sum(
    ctx: &Ctx<'_>,
    body: Expr,
    start: Expr,
    end: Option<Expr>,
    replay: Option<Expr>,
) -> Result<Option<Answer>, Error> {
    let Some(Term {
        core,
        poly,
        scale,
        zeros,
        poles,
        arguments,
    }) = Term::read(ctx, body)?
    else {
        return Ok(None);
    };
    let zero = int(ctx, 0)?;
    let one = int(ctx, 1)?;
    let upper = end.map(|b| ctx.add(b, one)).transpose()?;
    for bound in [Some(start), end].into_iter().flatten() {
        if !ctx
            .facts(bound)?
            .domain
            .standard
            .contains(StandardDomain::INTEGERS)
        {
            return Ok(None);
        }
    }
    if let Some(end) = end
        && proved(ctx, B::Less, end, start)?
    {
        return Ok(None);
    }
    for (offset, slope) in arguments {
        let check = if slope > 0 {
            start
        } else if let Some(upper) = upper {
            upper
        } else {
            return Ok(None);
        };
        let first = ctx.add(int(ctx, offset)?, ctx.multiply(check, int(ctx, slope)?)?)?;
        if !proved(ctx, B::LessOrEqual, zero, first)? {
            return Ok(None);
        }
    }
    // If the exact ratio has eventually strictly contracting magnitude,
    // then the rational multiplier of the term still has a zero limit.
    if upper.is_none()
        && !(zeros.len() < poles.len()
            || (zeros.len() == poles.len()
                && scale.abs().subtract(&Rational::ONE, ctx.run())?.signum() < 0))
    {
        return Ok(None);
    }
    let Some(normal) = normal(ctx, zeros, poles, scale)? else {
        return Ok(None);
    };
    for root in normal.roots.iter().filter(|r| r.is_integer()) {
        let r = ctx.rational(root.clone())?;
        if !proved(ctx, B::Less, r, start)?
            && !upper
                .map(|end| proved(ctx, B::Less, end, r))
                .transpose()?
                .unwrap_or(false)
        {
            return Ok(None);
        }
    }
    let c = normal.c_extra.multiply(&poly, ctx.run())?;
    let x = if let Some(solution) = replay {
        let NodeView::Lambda { arity: 1, body } = ctx.view(solution)? else {
            return Ok(None);
        };
        let Some(x) = super::term::polynomial(ctx, body)? else {
            return Ok(None);
        };
        x
    } else {
        let Some(x) = solve(ctx, &normal.a, &normal.b_previous, &c)? else {
            return Ok(None);
        };
        x
    };
    let run = ctx.run();
    let residual = normal
        .a
        .multiply(&shift(ctx, &x, 1)?, run)?
        .subtract(&normal.b_previous.multiply(&x, run)?, run)?;
    if residual != c {
        return Ok(None);
    }
    let numerator = expression(ctx, &normal.b_previous.multiply(&x, ctx.run())?)?;
    // Cancel the polynomial prefactor symbolically before evaluating the
    // primitive: R can have a removable pole at a zero of the summand.
    let primitive = ctx.lambda(
        1,
        ctx.multiply(
            core,
            div(ctx, numerator, expression(ctx, &normal.c_extra)?)?,
        )?,
    )?;
    let initial = binder::instantiate(ctx, primitive, &[start])?;
    let final_value = if let Some(upper) = upper {
        binder::instantiate(ctx, primitive, &[upper])?
    } else {
        zero
    };
    let mut value = sub(ctx, final_value, initial)?;
    if let Some(end) = end
        && !proved(ctx, B::LessOrEqual, start, end)?
    {
        let empty = ctx.construct_builtin(B::Less, &[end, start])?;
        value = ctx.construct_builtin(
            B::Piecewise,
            &[zero, empty, value, ctx.construct_builtin(B::True, &[])?],
        )?;
    }
    let (witness, solution) = if replay.is_some() || ctx.recording() {
        (
            div(ctx, numerator, expression(ctx, &c)?)?,
            ctx.lambda(1, expression(ctx, &x)?)?,
        )
    } else {
        (zero, zero)
    };
    Ok(Some(Answer {
        value,
        witness,
        solution,
    }))
}
