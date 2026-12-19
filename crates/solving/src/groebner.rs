//! `method="groebner"`: polynomial systems with rational coefficients and
//! no parameters, through the reduced lexicographic Gröbner basis (the
//! first unknown the largest).
//!
//! - Basis `[1]`: no solution (none over the complex numbers, so none in
//!   any domain).
//! - Zero-dimensional: the basis is triangular. The last unknown's
//!   polynomial is solved exactly; at each root the rest of the basis is
//!   solved again over the rationals or, for a single remaining coordinate,
//!   by a supported exact formula at an algebraic root. In shape position
//!   (`xᵢ = gᵢ(xₙ)`) the values can be read off directly.
//!   Complete: every common zero has its last coordinate among those
//!   roots.
//! - Positive-dimensional (infinitely many complex solutions, and the
//!   basis is a polynomial graph): eliminate dependent coordinates and
//!   range the remaining free coordinates over their declared domains.

use verin_kernel::{Error, Expr, Truth, Value};

use crate::build::{self, mentions};
use crate::operation::Solver;
use crate::polynomial::{self, Polynomial};
use crate::value::{self, Case};

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    _polynomials: &[Polynomial],
    unknowns: &[Expr],
) -> Result<Vec<Case>, Error> {
    let ctx = solver.ctx;
    let list = |items: &[Expr]| Value::List(items.iter().map(|&e| Value::Expr(e)).collect());
    let basis = build::operation_list(
        ctx,
        "groebner_basis",
        &[
            list(forms),
            list(unknowns),
            Value::Text("lexicographic".into()),
            Value::Nothing,
        ],
    )?;
    if basis
        .iter()
        .any(|&b| !mentions(ctx, b, unknowns).unwrap_or(true))
    {
        return value::always(ctx, value::empty_set(ctx)?);
    }
    let zero_dimensional = matches!(
        ctx.call_named(
            "is_zero_dimensional",
            &[list(forms), list(unknowns), Value::Nothing]
        )?,
        Value::Bool(true)
    );
    if !zero_dimensional {
        let mut polys = Vec::new();
        for &b in &basis {
            let Some(p) = polynomial::read(ctx, b, unknowns)? else {
                return solver.unsolved(forms, unknowns);
            };
            polys.push(p);
        }
        if let Some(cases) = crate::elimination::solve(solver, &basis, &polys, unknowns, 0)? {
            return crate::domain::restrict(solver, cases, forms, unknowns);
        }
        return solver.unsolved(forms, unknowns);
    }
    let set = triangular(solver, forms, &basis, unknowns)?;
    let cases = value::always(ctx, set)?;
    crate::domain::restrict(solver, cases, forms, unknowns)
}

/// The solutions of a zero-dimensional lexicographic basis.
fn triangular(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    basis: &[Expr],
    unknowns: &[Expr],
) -> Result<Expr, Error> {
    let ctx = solver.ctx;
    let n = unknowns.len();
    let last = unknowns[n - 1];
    let others = &unknowns[..n - 1];
    let mut last_polynomial = None;
    let mut rest = Vec::new();
    for &b in basis {
        if mentions(ctx, b, others)? {
            rest.push(b);
        } else if last_polynomial.is_none() {
            last_polynomial = Some(b);
        }
    }
    let Some(h) = last_polynomial else {
        return solver.unsolved_set(forms, unknowns);
    };
    let Some(p) = polynomial::read(ctx, h, &[last])? else {
        return solver.unsolved_set(forms, unknowns);
    };
    let roots_cases = crate::univariate::solve(solver, &[h], &[p], last, 0)?;
    let [roots_case] = roots_cases.as_slice() else {
        return solver.unsolved_set(forms, unknowns);
    };
    let Some(roots) = value::finite_members(ctx, roots_case.set)? else {
        return solver.unsolved_set(forms, unknowns);
    };
    if n == 1 {
        return value::finite_set(ctx, &roots);
    }
    let shape = shape(ctx, &rest, others, last)?;
    let mut members = Vec::new();
    let mut unsolved = Vec::new();
    for root in roots {
        let at = [(last, root)];
        if let Some(shape) = &shape {
            let mut values = Vec::with_capacity(n);
            for &g in shape {
                let Some(v) = build::substitute(ctx, g, &at)? else {
                    return solver.unsolved_set(forms, unknowns);
                };
                values.push(build::simplify_value(ctx, v)?);
            }
            values.push(root);
            members.push(value::element(ctx, &values)?);
            continue;
        }
        let rational_root = build::rational_value(ctx, root)?.is_some();
        if !rational_root && others.len() != 1 {
            unsolved.push(residual_fibre(solver, forms, unknowns, last, root)?);
            continue;
        }
        let mut specialized = Vec::with_capacity(rest.len());
        for &b in &rest {
            let Some(v) = build::substitute(ctx, b, &at)? else {
                return solver.unsolved_set(forms, unknowns);
            };
            specialized.push(build::simplify_value(ctx, v)?);
        }
        let found = if rational_root {
            let inner = solver.solve(&specialized, others, 0)?;
            finite_fibre(ctx, &inner)?
        } else {
            algebraic_fibre(solver, &specialized, others[0])?
        };
        let Some(found) = found else {
            unsolved.push(residual_fibre(solver, forms, unknowns, last, root)?);
            continue;
        };
        for element in found {
            let mut values = value::element_values(ctx, element, n - 1)?;
            values.push(root);
            members.push(value::element(ctx, &values)?);
        }
    }
    let mut sets = vec![value::finite_set(ctx, &members)?];
    sets.extend(unsolved);
    value::union(ctx, &sets)
}

/// For one remaining coordinate the existing exact univariate solver can
/// use its linear and quadratic formulas on the specialized coefficients.
/// Accept only an unconditional finite fibre, including a proved empty one.
fn algebraic_fibre(
    solver: &Solver<'_, '_>,
    specialized: &[Expr],
    unknown: Expr,
) -> Result<Option<Vec<Expr>>, Error> {
    let ctx = solver.ctx;
    let mut forms = Vec::new();
    let mut polys = Vec::new();
    for &f in specialized {
        if !mentions(ctx, f, &[unknown])? {
            let zero = build::integer(ctx, 0)?;
            match build::decide(ctx, build::equal(ctx, f, zero)?)? {
                Truth::True => continue,
                Truth::False => return Ok(Some(Vec::new())),
                _ => return Ok(None),
            }
        }
        let Some(p) = polynomial::read(ctx, f, &[unknown])? else {
            return Ok(None);
        };
        forms.push(f);
        polys.push(p);
    }
    let Some(lowest) = polys.iter().min_by_key(|p| p.total_degree()) else {
        return Ok(None);
    };
    if lowest.total_degree() > 2 && !lowest.is_rational(ctx)? {
        return Ok(None);
    }
    let cases = crate::univariate::solve(solver, &forms, &polys, unknown, 0)?;
    finite_fibre(ctx, &cases)
}

fn finite_fibre(ctx: &verin_kernel::Ctx<'_>, cases: &[Case]) -> Result<Option<Vec<Expr>>, Error> {
    let [case] = cases else { return Ok(None) };
    if build::decide(ctx, case.condition)? != Truth::True {
        return Ok(None);
    }
    value::finite_members(ctx, case.set)
}

fn residual_fibre(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    unknowns: &[Expr],
    last: Expr,
    root: Expr,
) -> Result<Expr, Error> {
    let mut with_root = forms.to_vec();
    with_root.push(build::subtract(solver.ctx, last, root)?);
    solver.unsolved_set(&with_root, unknowns)
}

/// For a basis in shape position (`αᵢ·xᵢ + rᵢ(xₙ)` for every other
/// unknown, `αᵢ` rational), the values `xᵢ = -rᵢ/αᵢ` as polynomials in
/// the last unknown, in the unknowns' order.
fn shape(
    ctx: &verin_kernel::Ctx<'_>,
    rest: &[Expr],
    others: &[Expr],
    last: Expr,
) -> Result<Option<Vec<Expr>>, Error> {
    if rest.len() != others.len() {
        return Ok(None);
    }
    let mut values: Vec<Option<Expr>> = vec![None; others.len()];
    let mut all = others.to_vec();
    all.push(last);
    for &b in rest {
        let Some(p) = polynomial::read(ctx, b, &all)? else {
            return Ok(None);
        };
        let used: Vec<usize> = p
            .used(all.len())
            .into_iter()
            .filter(|&i| i < others.len())
            .collect();
        let [index] = used.as_slice() else {
            return Ok(None);
        };
        let mut linear = None;
        let mut remainder = Vec::new();
        for (exponents, coefficient) in &p.terms {
            match exponents[*index] {
                0 => remainder.push((exponents.clone(), *coefficient)),
                1 if exponents.iter().sum::<u32>() == 1 => linear = Some(*coefficient),
                _ => return Ok(None),
            }
        }
        let Some(alpha) = linear else {
            return Ok(None);
        };
        if build::rational_value(ctx, alpha)?.is_none() || values[*index].is_some() {
            return Ok(None);
        }
        let remainder = polynomial::expression(ctx, &Polynomial { terms: remainder }, &all)?;
        let value = build::divide(ctx, build::negate(ctx, remainder)?, alpha)?;
        values[*index] = Some(value);
    }
    Ok(values.into_iter().collect())
}
