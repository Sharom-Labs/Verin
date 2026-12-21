//! `method="groebner"`: polynomial systems with rational coefficients and
//! no parameters, through the reduced lexicographic Gröbner basis (the
//! first unknown the largest).
//!
//! - Basis `[1]`: no solution (none over the complex numbers, so none in
//!   any domain).
//! - Zero-dimensional: the basis is triangular. The last unknown's
//!   polynomial is solved exactly; at each root the rest of the basis is
//!   solved again over the rationals or, one coordinate at a time, by
//!   supported exact formulas at algebraic roots. In shape position
//!   (`xᵢ = gᵢ(xₙ)`) the values can be read off directly.
//!   Complete: every common zero has its last coordinate among those
//!   roots.
//! - Positive-dimensional (infinitely many complex solutions, and the
//!   basis is a polynomial graph): eliminate dependent coordinates and
//!   range the remaining free coordinates over their declared domains.

mod shape_lift;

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
    let mut polys = Vec::with_capacity(basis.len());
    for &b in &basis {
        let Some(p) = polynomial::read(ctx, b, unknowns)? else {
            return solver.unsolved(forms, unknowns);
        };
        polys.push(p);
    }
    if !has_finite_quotient(&polys, unknowns.len()) {
        if let Some(cases) = crate::elimination::solve(solver, &basis, &polys, unknowns, 0)? {
            return crate::domain::restrict(solver, cases, forms, unknowns);
        }
        return solver.unsolved(forms, unknowns);
    }
    let set = triangular(solver, forms, &basis, &polys, unknowns)?;
    let cases = value::always(ctx, set)?;
    crate::domain::restrict(solver, cases, forms, unknowns)
}

/// A proper ideal has finite quotient precisely when its leading ideal
/// contains a pure power of every variable. The lex basis already exposes
/// those leaders; no second change of order or basis computation is needed.
fn has_finite_quotient(basis: &[Polynomial], variables: usize) -> bool {
    let mut bounded = vec![false; variables];
    for p in basis {
        let Some((leader, _)) = p
            .terms
            .iter()
            .max_by(|(left, _), (right, _)| left.cmp(right))
        else {
            continue;
        };
        let mut support = leader.iter().enumerate().filter(|&(_, &power)| power != 0);
        if let (Some((index, _)), None) = (support.next(), support.next()) {
            bounded[index] = true;
        }
    }
    bounded.into_iter().all(|covered| covered)
}

/// The solutions of a zero-dimensional lexicographic basis.
fn triangular(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    basis: &[Expr],
    polynomials: &[Polynomial],
    unknowns: &[Expr],
) -> Result<Expr, Error> {
    let ctx = solver.ctx;
    let n = unknowns.len();
    let last = unknowns[n - 1];
    let others = &unknowns[..n - 1];
    let mut last_polynomial = None;
    let mut rest = Vec::new();
    let mut rest_polynomials = Vec::new();
    for (&b, p) in basis.iter().zip(polynomials) {
        if p.terms
            .iter()
            .any(|(powers, _)| powers[..n - 1].iter().any(|&power| power != 0))
        {
            rest.push(b);
            rest_polynomials.push(p);
        } else if last_polynomial.is_none() {
            last_polynomial = Some((b, p));
        }
    }
    let Some((h, p)) = last_polynomial else {
        return solver.unsolved_set(forms, unknowns);
    };
    let p = Polynomial {
        terms: p
            .terms
            .iter()
            .map(|(powers, coefficient)| (vec![powers[n - 1]], *coefficient))
            .collect(),
    };
    let roots_cases = crate::univariate::solve(solver, &[h], std::slice::from_ref(&p), last, 0)?;
    let [roots_case] = roots_cases.as_slice() else {
        return solver.unsolved_set(forms, unknowns);
    };
    let Some(roots) = value::finite_members(ctx, roots_case.set)? else {
        return solver.unsolved_set(forms, unknowns);
    };
    if n == 1 {
        return value::finite_set(ctx, &roots);
    }
    let shape = shape(ctx, &rest_polynomials, unknowns)?;
    // Keep high-degree projections in the common root when there is no
    // coordinate membership to decide. Small triangular systems retain
    // their compact canonical algebraic values.
    let keep_in_root = if shape.is_some() && p.total_degree() > 4 {
        others
            .iter()
            .map(
                |&unknown| Ok(crate::domain::of(ctx, unknown)? == crate::domain::Domain::Complexes),
            )
            .collect::<Result<Vec<_>, Error>>()?
    } else {
        vec![false; others.len()]
    };
    let wide_coordinate = shape.as_ref().is_some_and(|coordinates| {
        coordinates
            .iter()
            .zip(&keep_in_root)
            .any(|(coordinate, &keep)| keep && shape_lift::worth_reducing(coordinate.row, n - 1))
    });
    let mut members = Vec::new();
    let mut unsolved = Vec::new();
    let mut fibre_budget = 128;
    for root in roots {
        let at = [(last, root)];
        if let Some(shape) = &shape {
            let mut values = Vec::with_capacity(n);
            let indexed = build::is_call(ctx, root, "root")?;
            let relation = if wide_coordinate && !indexed {
                shape_lift::Relation::of(ctx, root)?
            } else {
                None
            };
            for (pivot, (coordinate, &keep)) in shape.iter().zip(&keep_in_root).enumerate() {
                if keep
                    && let Some(relation) = &relation
                    && let Some(lifted) = relation.coordinate(
                        ctx,
                        root,
                        coordinate.row,
                        pivot,
                        n - 1,
                        coordinate.lead,
                    )?
                {
                    values.push(lifted);
                    continue;
                }
                let Some(v) = build::substitute(ctx, coordinate.value, &at)? else {
                    return solver.unsolved_set(forms, unknowns);
                };
                values.push(if indexed && keep {
                    v
                } else {
                    build::simplify_value(ctx, v)?
                });
            }
            values.push(root);
            members.push(value::element(ctx, &values)?);
            continue;
        }
        if build::rational_value(ctx, root)?.is_none() {
            let mut search = Fibres {
                solver,
                forms,
                unknowns,
                budget: &mut fibre_budget,
                members: &mut members,
                unsolved: &mut unsolved,
            };
            search.extend(&rest, &mut vec![(last, root)])?;
            continue;
        }
        let Some(specialized) = specialize(ctx, &rest, at[0])? else {
            unsolved.push(residual_fibre(solver, forms, unknowns, &at)?);
            continue;
        };
        let inner = solver.solve(&specialized, others, 0)?;
        let Some(found) = finite_fibre(ctx, &inner)? else {
            unsolved.push(residual_fibre(solver, forms, unknowns, &at)?);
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

/// Restrict the triangular basis one coordinate at a time. At each node,
/// the ready equations are imposed now and the rest survive into *each*
/// child. A residual keeps all fixed coordinates, not only the first root.
struct Fibres<'a, 'c, 'w> {
    solver: &'a Solver<'c, 'w>,
    forms: &'a [Expr],
    unknowns: &'a [Expr],
    budget: &'a mut usize,
    members: &'a mut Vec<Expr>,
    unsolved: &'a mut Vec<Expr>,
}

impl Fibres<'_, '_, '_> {
    fn extend(&mut self, basis: &[Expr], suffix: &mut Vec<(Expr, Expr)>) -> Result<(), Error> {
        let ctx = self.solver.ctx;
        ctx.check()?;
        if *self.budget == 0 {
            return self.residual(suffix);
        }
        *self.budget -= 1;
        let Some(specialized) = specialize(ctx, basis, suffix[suffix.len() - 1])? else {
            return self.residual(suffix);
        };
        let remaining = &self.unknowns[..self.unknowns.len() - suffix.len()];
        let Some((&last, prefix)) = remaining.split_last() else {
            // A leaf has consumed all its equations. Any pending equation
            // here signals that the fibre could not be finished exactly.
            if !specialized.is_empty() {
                return self.residual(suffix);
            }
            let values: Vec<_> = suffix.iter().rev().map(|&(_, root)| root).collect();
            self.members.push(value::element(ctx, &values)?);
            return Ok(());
        };
        let mut ready = Vec::new();
        let mut rest = Vec::new();
        for f in specialized {
            if mentions(ctx, f, prefix)? {
                rest.push(f);
            } else {
                ready.push(f);
            }
        }
        let Some(roots) = algebraic_fibre(self.solver, &ready, last)? else {
            return self.residual(suffix);
        };
        for root in roots {
            suffix.push((last, root));
            self.extend(&rest, suffix)?;
            suffix.pop();
        }
        Ok(())
    }

    fn residual(&mut self, suffix: &[(Expr, Expr)]) -> Result<(), Error> {
        self.unsolved.push(residual_fibre(
            self.solver,
            self.forms,
            self.unknowns,
            suffix,
        )?);
        Ok(())
    }
}

fn specialize(
    ctx: &verin_kernel::Ctx<'_>,
    forms: &[Expr],
    at: (Expr, Expr),
) -> Result<Option<Vec<Expr>>, Error> {
    let mut specialized = Vec::with_capacity(forms.len());
    for &f in forms {
        let Some(value) = build::substitute(ctx, f, &[at])? else {
            return Ok(None);
        };
        specialized.push(build::simplify_value(ctx, value)?);
    }
    Ok(Some(specialized))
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
    suffix: &[(Expr, Expr)],
) -> Result<Expr, Error> {
    let mut with_roots = forms.to_vec();
    for &(coordinate, root) in suffix {
        with_roots.push(build::subtract(solver.ctx, coordinate, root)?);
    }
    solver.unsolved_set(&with_roots, unknowns)
}

/// For a basis in shape position (`αᵢ·xᵢ + rᵢ(xₙ)` for every other
/// unknown, `αᵢ` rational), the values `xᵢ = -rᵢ/αᵢ` as polynomials in
/// the last unknown, in the unknowns' order.
#[derive(Clone, Copy)]
struct Coordinate<'p> {
    value: Expr,
    row: &'p Polynomial,
    lead: Expr,
}

fn shape<'p>(
    ctx: &verin_kernel::Ctx<'_>,
    rest: &[&'p Polynomial],
    unknowns: &[Expr],
) -> Result<Option<Vec<Coordinate<'p>>>, Error> {
    let others = unknowns.len() - 1;
    if rest.len() != others {
        return Ok(None);
    }
    let mut values = vec![None; others];
    for &p in rest {
        let used: Vec<usize> = p
            .used(unknowns.len())
            .into_iter()
            .filter(|&i| i < others)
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
        let remainder = polynomial::expression(ctx, &Polynomial { terms: remainder }, unknowns)?;
        let value = build::divide(ctx, build::negate(ctx, remainder)?, alpha)?;
        values[*index] = Some(Coordinate {
            value,
            row: p,
            lead: alpha,
        });
    }
    Ok(values.into_iter().collect())
}
