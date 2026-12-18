//! A product is zero where one of its factors is: `x·(cos(x) − x) = 0`
//! is `{0} ∪ solve(cos(x) − x = 0)`. The equation is factored, each factor
//! mentioning the unknown is solved, and a solution is kept only where
//! the whole product is defined there (`x·log(x) = 0` has no solution at
//! `0`). Part of `"auto"`, for equations that are not polynomials.

use verin_kernel::{BuiltinFunction, Error, Expr, NodeView, Truth, Value};

use crate::build::{self, builtin_arguments, mentions};
use crate::operation::Solver;
use crate::value::{self, Case};

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    form: Expr,
    unknown: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let factored = match ctx.call_named("factor", &[Value::Expr(form)]) {
        Ok(Value::Expr(e)) => ctx.force(e)?,
        Ok(_) => return Ok(None),
        Err(error) if matches!(error.kind, verin_kernel::ErrorKind::LimitReached { .. }) => {
            return Err(error);
        }
        Err(_) => return Ok(None),
    };
    let factored = match ctx.view(factored)? {
        NodeView::Guarded { value, .. } => value,
        _ => factored,
    };
    let Some(parts) = builtin_arguments(ctx, factored, BuiltinFunction::Multiply)? else {
        return Ok(None);
    };
    let mut factors = Vec::new();
    for &part in parts {
        let base = match builtin_arguments(ctx, part, BuiltinFunction::Power)? {
            Some(&[base, exponent]) if matches!(ctx.view(exponent)?, NodeView::Integer(n) if !n.is_negative()) => {
                base
            }
            _ => part,
        };
        if mentions(ctx, base, &[unknown])? && !factors.contains(&base) {
            factors.push(base);
        }
    }
    if factors.len() < 2 {
        return Ok(None);
    }
    let unknowns = [unknown];
    // Every combination of the factors' cases.
    let mut combined = vec![(build::truth(ctx, true)?, Vec::<Expr>::new())];
    for &factor in &factors {
        let cases = solver.solve(&[factor], &unknowns, depth + 1)?;
        let mut next = Vec::new();
        for (condition, sets) in &combined {
            for case in &cases {
                if let Some(c) = build::conjunction(ctx, &[*condition, case.condition])? {
                    let mut sets = sets.clone();
                    sets.push(case.set);
                    next.push((c, sets));
                }
            }
        }
        combined = next;
    }
    let mut result = Vec::with_capacity(combined.len());
    for (condition, sets) in combined {
        let mut parts = Vec::new();
        for set in sets {
            parts.extend(value::union_parts(ctx, set)?);
        }
        let mut members = Vec::new();
        let mut others = Vec::new();
        for part in parts {
            match value::finite_members(ctx, part)? {
                Some(candidates) => {
                    for member in candidates {
                        if defined_at(solver, form, unknown, member)? == Truth::True {
                            members.push(member);
                        } else if matches!(
                            defined_at(solver, form, unknown, member)?,
                            Truth::Unknown | Truth::UnknownWith(_)
                        ) {
                            others.push(solver.unsolved_set(&[form], &unknowns)?);
                        }
                    }
                }
                None if value::is_unsolved(ctx, part)? => others.push(part),
                // A family: kept only when the product is a polynomial
                // apart from the factor solved (always defined).
                None => others.push(solver.unsolved_set(&[form], &unknowns)?),
            }
        }
        let mut sets = vec![value::finite_set(ctx, &members)?];
        sets.extend(others);
        result.push(Case {
            condition,
            set: value::union(ctx, &sets)?,
        });
    }
    Ok(Some(result))
}

/// Whether the product is defined at `member` (substitution raises
/// `Undefined` where it is not).
fn defined_at(
    solver: &Solver<'_, '_>,
    form: Expr,
    unknown: Expr,
    member: Expr,
) -> Result<Truth, Error> {
    Ok(
        match build::substitute(solver.ctx, form, &[(unknown, member)])? {
            Some(_) => Truth::True,
            None => Truth::False,
        },
    )
}
