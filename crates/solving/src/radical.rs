//! Eliminate principal rational powers over Q. Each occurrence of a
//! radical is represented by a fresh variable with a defining equation.
//! Projection forgets the branch, so only exact substitution in the
//! original equation can promote a projected root to a solution.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, NodeView, Truth, Value};

use crate::{
    build, domain,
    operation::Solver,
    polynomial, univariate,
    value::{self, Case},
};

// Bound the size of the elimination, not the precision of the answer.
const MAX_DEGREE: u32 = 32;

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    x: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    for &form in forms {
        let Some(roots) = projected_roots(solver, form, x, depth)? else {
            continue;
        };
        return check_candidates(ctx, forms, x, roots).map(Some);
    }
    Ok(None)
}

fn projected_roots(
    solver: &Solver<'_, '_>,
    form: Expr,
    x: Expr,
    depth: u32,
) -> Result<Option<Vec<Expr>>, Error> {
    let ctx = solver.ctx;
    let mut tower = Tower {
        ctx,
        x,
        radicals: Vec::new(),
        degree_product: 1,
        remaining: 128,
    };
    let Some((mut projection, _)) = tower.read(form)? else {
        return Ok(None);
    };
    if tower.radicals.is_empty() {
        return Ok(None);
    }
    let mut vars = vec![x];
    vars.extend(tower.radicals.iter().map(|&(_, y, _)| y));
    for &(_, y, relation) in tower.radicals.iter().rev() {
        let Some(p) = polynomial::read(ctx, projection, &vars)? else {
            return Ok(None);
        };
        if !p.is_rational(ctx)? || p.total_degree() > MAX_DEGREE || p.terms.is_empty() {
            return Ok(None);
        }
        if build::mentions(ctx, projection, &[y])? {
            projection = build::operation(
                ctx,
                "resultant",
                &[
                    Value::Expr(projection),
                    Value::Expr(relation),
                    Value::Expr(y),
                ],
            )?;
        }
        vars.pop();
    }
    let Some(p) = polynomial::read(ctx, projection, &[x])? else {
        return Ok(None);
    };
    if !p.is_rational(ctx)? || p.total_degree() > MAX_DEGREE || p.terms.is_empty() {
        return Ok(None);
    }
    let roots = univariate::solve(solver, &[projection], &[p], x, depth)?;
    let [case] = roots.as_slice() else {
        return Ok(None);
    };
    value::finite_members(ctx, case.set)
}

fn check_candidates(
    ctx: &Ctx<'_>,
    forms: &[Expr],
    x: Expr,
    roots: Vec<Expr>,
) -> Result<Vec<Case>, Error> {
    let mut members = Vec::new();
    let mut remainder = Vec::new();
    'candidate: for root in roots {
        ctx.check()?;
        let mut verified = match domain::admits(ctx, root, x)? {
            Truth::True => true,
            Truth::False => continue,
            _ => false,
        };
        for &form in forms {
            match vanishes_at(ctx, form, x, root)? {
                Truth::True => {}
                Truth::False => continue 'candidate,
                _ => verified = false,
            }
        }
        if verified {
            members.push(root);
        } else {
            remainder.push(root);
        }
    }
    let mut parts = vec![value::finite_set(ctx, &members)?];
    if !remainder.is_empty() {
        // Preserve the whole input system, not just the projected equation.
        let candidates = value::finite_set(ctx, &remainder)?;
        let zero = build::integer(ctx, 0)?;
        let mut equations = forms
            .iter()
            .map(|&form| build::equal(ctx, form, zero))
            .collect::<Result<Vec<_>, _>>()?;
        equations.push(crate::request::member(ctx, x, candidates)?);
        parts.push(crate::function::unsolved(ctx, &equations, &[x])?);
    }
    value::always(ctx, value::union(ctx, &parts)?)
}

struct Tower<'a, 'w> {
    ctx: &'a Ctx<'w>,
    x: Expr,
    // The original power, the new variable, and its defining polynomial.
    // Inner powers precede outer powers, so reverse elimination is safe.
    radicals: Vec<(Expr, Expr, Expr)>,
    degree_product: u32,
    remaining: u32,
}

impl Tower<'_, '_> {
    fn read(&mut self, e: Expr) -> Result<Option<(Expr, u32)>, Error> {
        let ctx = self.ctx;
        ctx.check()?;
        if self.remaining == 0 {
            return Ok(None);
        }
        self.remaining -= 1;
        if e == self.x {
            return Ok(Some((e, 1)));
        }
        if build::rational_value(ctx, e)?.is_some() {
            return Ok(Some((e, 0)));
        }
        if let Some(&(_, y, _)) = self.radicals.iter().find(|&&(power, _, _)| power == e) {
            return Ok(Some((y, 1)));
        }
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            return Ok(None);
        };
        if function == F::Add.id() || function == F::Multiply.id() {
            let mut terms = Vec::with_capacity(arguments.len());
            let mut degree = 0;
            for &arg in arguments {
                let Some((term, d)) = self.read(arg)? else {
                    return Ok(None);
                };
                degree = if function == F::Add.id() {
                    degree.max(d)
                } else {
                    degree + d
                };
                if degree > MAX_DEGREE {
                    return Ok(None);
                }
                terms.push(term);
            }
            return Ok(Some((ctx.construct(function, &terms)?, degree)));
        }
        if function != F::Power.id() {
            return Ok(None);
        }
        let [base, exponent] = arguments else {
            return Ok(None);
        };
        let Some(q) = build::rational_value(ctx, *exponent)? else {
            return Ok(None);
        };
        let (Some(n @ -16..=16), Some(d @ 1..=16)) =
            (q.numerator().to_i64(), q.denominator().to_i64())
        else {
            return Ok(None);
        };
        let Some((base, base_degree)) = self.read(*base)? else {
            return Ok(None);
        };
        let degree = base_degree * n.unsigned_abs() as u32;
        if degree > MAX_DEGREE {
            return Ok(None);
        }
        if d == 1 && n >= 0 {
            return Ok(Some((ctx.power(base, *exponent)?, degree)));
        }
        if self.radicals.len() >= 5
            || self.degree_product * d as u32 > MAX_DEGREE
            || (n < 0 && degree + d as u32 > MAX_DEGREE)
        {
            return Ok(None);
        }
        self.degree_product *= d as u32;
        let y = ctx.fresh_symbol(u32::MAX - self.radicals.len() as u32, Default::default())?;
        let lhs = ctx.power(y, build::integer(ctx, d)?)?;
        let power = ctx.power(base, build::integer(ctx, n.abs())?)?;
        let relation = if n < 0 {
            // A reciprocal is defined only where its base is nonzero.
            // Multiplying through gives a necessary polynomial relation.
            build::subtract(
                ctx,
                build::multiply(ctx, &[lhs, power])?,
                build::integer(ctx, 1)?,
            )?
        } else {
            build::subtract(ctx, lhs, power)?
        };
        self.radicals.push((e, y, relation));
        Ok(Some((y, 1)))
    }
}

fn vanishes_at(ctx: &Ctx<'_>, form: Expr, x: Expr, root: Expr) -> Result<Truth, Error> {
    let Some(at) = build::substitute(ctx, form, &[(x, root)])? else {
        return Ok(Truth::False);
    };
    let at = if let NodeView::Guarded { value, conditions } = ctx.view(at)? {
        for &condition in conditions {
            match build::decide(ctx, condition)? {
                Truth::True => {}
                other => return Ok(other),
            }
        }
        value
    } else {
        at
    };
    let zero = build::integer(ctx, 0)?;
    let direct = build::decide(ctx, build::equal(ctx, at, zero)?)?;
    if matches!(direct, Truth::True | Truth::False) {
        return Ok(direct);
    }
    match build::operation(ctx, "to_root", &[Value::Expr(at)]) {
        // `to_root` selects the exact conjugate. The canonical root of the
        // minimal polynomial t is the integer zero, not a root node.
        Ok(exact) if exact == zero => Ok(Truth::True),
        Ok(_) => Ok(Truth::False),
        Err(error) if matches!(error.kind, ErrorKind::Interrupted { .. }) => Err(error),
        Err(_) => Ok(Truth::Unknown),
    }
}
