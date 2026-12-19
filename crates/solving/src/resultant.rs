//! Project a rational system onto one coordinate. A resultant is only a
//! necessary condition: the leading coefficients can vanish together.
//! Specialize *all* input equations at each candidate before lifting it.
use crate::{
    build, domain,
    operation::Solver,
    polynomial, univariate,
    value::{self, Case},
};
use verin_kernel::{Ctx, Error, Expr, Truth, Value};

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    vars: &[Expr],
    depth: u32,
) -> Result<Vec<Case>, Error> {
    let ctx = solver.ctx;
    let [x, y] = vars else {
        return solver.unsolved(forms, vars);
    };
    for (eliminate, keep, reverse) in [(*x, *y, false), (*y, *x, true)] {
        let Some(h) = projection(ctx, forms, eliminate)? else {
            continue;
        };
        let Some(p) = polynomial::read(ctx, h, &[keep])? else {
            continue;
        };
        if !p.is_rational(ctx)? {
            continue;
        }
        let lift = if forms.len() == 2 {
            linear_lift(ctx, forms, eliminate, keep, &p)?
        } else {
            None
        };
        let roots = univariate::solve(solver, &[h], &[p], keep, depth)?;
        let [case] = roots.as_slice() else { continue };
        let Some(roots) = value::finite_members(ctx, case.set)? else {
            continue;
        };
        let mut parts = vec![];
        for root in roots {
            let pair = |v| if reverse { [root, v] } else { [v, root] };
            ctx.check()?;
            if let Some(lift) = lift
                && let Some(v) = build::substitute(ctx, lift, &[(keep, root)])?
            {
                let v = build::simplify_value(ctx, v)?;
                parts.push(value::finite_set(ctx, &[build::tuple(ctx, &pair(v))?])?);
                continue;
            }
            let mut specialized = vec![];
            for &f in forms {
                let Some(at) = build::substitute(ctx, f, &[(keep, root)])? else {
                    return solver.unsolved(forms, vars);
                };
                let v = build::simplify_value(ctx, at)?;
                if !build::is_zero(ctx, v)? {
                    specialized.push(v)
                }
            }
            if specialized.is_empty() {
                parts.push(value::image_set(
                    ctx,
                    build::tuple(ctx, &pair(eliminate))?,
                    &[eliminate],
                )?);
                continue;
            }
            let mut candidates = vec![];
            let mut impossible = false;
            for &f in &specialized {
                if !build::mentions(ctx, f, &[eliminate])? {
                    match build::decide(ctx, build::equal(ctx, f, build::integer(ctx, 0)?)?)? {
                        Truth::True => continue,
                        Truth::False => {
                            impossible = true;
                            break;
                        }
                        _ => return solver.unsolved(forms, vars),
                    }
                }
                let Some(p) = polynomial::read(ctx, f, &[eliminate])? else {
                    return solver.unsolved(forms, vars);
                };
                candidates.push(p);
            }
            if impossible {
                continue;
            }
            if candidates.is_empty() || candidates.len() != specialized.len() {
                return solver.unsolved(forms, vars);
            }
            let cases = univariate::solve(solver, &specialized, &candidates, eliminate, depth)?;
            let [c] = cases.as_slice() else {
                return solver.unsolved(forms, vars);
            };
            let Some(values) = value::finite_members(ctx, c.set)? else {
                return solver.unsolved(forms, vars);
            };
            for v in values {
                parts.push(value::finite_set(ctx, &[build::tuple(ctx, &pair(v))?])?);
            }
        }
        return domain::restrict(
            solver,
            value::always(ctx, value::union(ctx, &parts)?)?,
            forms,
            vars,
        );
    }
    solver.unsolved(forms, vars)
}

/// Prefer a constraint already in the kept coordinate. Otherwise try
/// pairs: a common factor can make every resultant involving the first
/// equation vanish even though another pair gives a usable projection.
fn projection(ctx: &Ctx<'_>, forms: &[Expr], eliminate: Expr) -> Result<Option<Expr>, Error> {
    for &form in forms {
        ctx.check()?;
        if !build::mentions(ctx, form, &[eliminate])? {
            return Ok(Some(form));
        }
    }
    let mut attempts = 0;
    for (i, &first) in forms.iter().enumerate() {
        for &second in &forms[i + 1..] {
            ctx.check()?;
            if attempts == 64 {
                return Ok(None);
            }
            attempts += 1;
            let h = build::operation(
                ctx,
                "resultant",
                &[
                    Value::Expr(first),
                    Value::Expr(second),
                    Value::Expr(eliminate),
                ],
            )?;
            if !build::is_zero(ctx, h)? {
                return Ok(Some(h));
            }
        }
    }
    Ok(None)
}

/// If one of two equations is a(y)x + b(y) = 0 with a nonzero at
/// every projection root, each root lifts uniquely: Res = ±a^d f(-b/a).
/// For a linear a = k(y-t), h(y) = h(t)+(y-t)q(y) gives the polynomial
/// inverse -q(y)/(k h(t)) at every root of h, avoiding guarded division.
fn linear_lift(
    ctx: &Ctx<'_>,
    forms: &[Expr],
    x: Expr,
    y: Expr,
    h: &polynomial::Polynomial,
) -> Result<Option<Expr>, Error> {
    for &f in forms {
        let Some(p) = polynomial::read(ctx, f, &[x])? else {
            continue;
        };
        if p.total_degree() != 1 {
            continue;
        }
        let a = p.coefficient(ctx, &[1])?;
        let b = p.coefficient(ctx, &[0])?;
        if build::rational_value(ctx, a)?.is_some() {
            return Ok(Some(build::divide(ctx, build::negate(ctx, b)?, a)?));
        }
        let Some(a) = polynomial::read(ctx, a, &[y])? else {
            continue;
        };
        if a.total_degree() != 1 {
            continue;
        }
        let k = a.coefficient(ctx, &[1])?;
        let t = build::divide(ctx, build::negate(ctx, a.coefficient(ctx, &[0])?)?, k)?;
        let mut rem = build::integer(ctx, 0)?;
        let mut q = rem;
        for c in h.univariate(ctx, 0)?.into_iter().rev() {
            q = ctx.add(ctx.multiply(q, y)?, rem)?;
            rem = ctx.add(ctx.multiply(rem, t)?, c)?;
        }
        if !build::is_zero(ctx, rem)? {
            return Ok(Some(build::divide(
                ctx,
                ctx.multiply(b, q)?,
                ctx.multiply(k, rem)?,
            )?));
        }
    }
    Ok(None)
}
