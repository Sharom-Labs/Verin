//! A product is zero where one of its factors is: `x·(cos(x) − x) = 0`
//! is `{0} ∪ solve(cos(x) − x = 0)`. The equation is factored, each factor
//! mentioning the unknown is solved, and a solution is kept only where
//! the whole product is defined there (`x·log(x) = 0` has no solution at
//! `0`). A factor independent of the unknown can vanish on a parameter
//! case of its own; its zero set cannot be discarded. Part of `"auto"`,
//! for equations that are not polynomials.

use verin_algebra::zero::{Zero, classify};
use verin_checking::checkers::{ClosedEvaluation, evaluate_closed};
use verin_kernel::{BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, NodeView, Truth, Value};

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
        Err(error) if matches!(error.kind, verin_kernel::ErrorKind::Interrupted { .. }) => {
            return Err(error);
        }
        Err(_) => return Ok(None),
    };
    let factored = match ctx.view(factored)? {
        NodeView::Guarded { .. } => return Ok(None),
        _ => factored,
    };
    let Some(parts) = builtin_arguments(ctx, factored, F::Multiply)? else {
        return Ok(None);
    };
    let mut factors = Vec::new();
    let mut nonzero = Vec::new();
    let zero = build::integer(ctx, 0)?;
    for &part in parts {
        let base = match builtin_arguments(ctx, part, F::Power)? {
            Some(&[base, exponent]) if matches!(ctx.view(exponent)?, NodeView::Integer(n) if n.signum() > 0) => {
                base
            }
            _ => part,
        };
        if mentions(ctx, base, &[unknown])? {
            if !factors.contains(&base) {
                factors.push(base);
            }
        } else {
            let condition = build::not_equal(ctx, part, zero)?;
            if build::decide(ctx, condition)? != Truth::True {
                nonzero.push(condition);
            }
        }
    }
    if factors.len() < 2 {
        return Ok(None);
    }
    let unknowns = [unknown];
    let generic = build::conjunction(ctx, &nonzero)?;
    let vanishing = match generic {
        Some(c) if build::decide(ctx, c)? == Truth::True => None,
        Some(c) => Some(ctx.construct_builtin(F::Not, &[c])?),
        None => Some(build::truth(ctx, true)?),
    };
    let mut exceptional = Vec::new();
    if let Some(condition) = vanishing {
        let set = zero_factor_set(solver, form, unknown)?;
        exceptional.push(Case { condition, set });
    }
    let Some(generic) = generic else {
        return Ok(Some(exceptional));
    };
    // Every combination of the factors' cases.
    let mut combined = vec![(generic, Vec::<Expr>::new())];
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
    let mut total = None;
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
                        match defined_at(solver, form, unknown, member)? {
                            Truth::True => members.push(member),
                            Truth::False => {}
                            _ => others.push(solver.unsolved_set(&[form], &unknowns)?),
                        }
                    }
                }
                None => {
                    // Neither the members of a family nor those of an
                    // unsolved factor can be substituted one by one. If
                    // the original product has no domain requirements, all
                    // the factor's solutions are valid without such a check.
                    if total.is_none() {
                        total = Some(
                            verin_core_functions::generator_guards(ctx, &[form], &[])?.is_empty(),
                        );
                    }
                    if total == Some(true)
                        && (value::is_unsolved(ctx, part)?
                            || value::image_parts(ctx, part)?.is_some())
                    {
                        others.push(part);
                    } else {
                        others.push(solver.unsolved_set(&[form], &unknowns)?);
                    }
                }
            }
        }
        let mut sets = Vec::new();
        if !members.is_empty() {
            sets.push(value::finite_set(ctx, &members)?);
        }
        sets.extend(others);
        result.push(Case {
            condition,
            set: value::union(ctx, &sets)?,
        });
    }
    result.extend(exceptional);
    Ok(Some(result))
}

/// A zero independent factor makes the product zero on the original
/// domain, not on points like `0·log(0)`. A domain walk recovers poles
/// even when no syntactic guard had been attached yet.
fn zero_factor_set(solver: &Solver<'_, '_>, form: Expr, unknown: Expr) -> Result<Expr, Error> {
    let ctx = solver.ctx;
    let guards = verin_core_functions::generator_guards(ctx, &[form], &[])?;
    for &guard in &guards {
        // The walk can also emit reflexive equalities for opaque calls:
        // they assert existence but don't characterize the domain here.
        if !build::is_builtin(ctx, guard, F::NotEqual)? {
            return solver.unsolved_set(&[form], &[unknown]);
        }
    }
    let Some(condition) = build::qualification(ctx, &guards)? else {
        return value::empty_set(ctx);
    };
    let restriction = (!build::is_builtin(ctx, condition, F::True)?).then_some(condition);
    value::image_set_where(ctx, unknown, &[unknown], restriction)
}

/// Whether the product is defined at `member`. Substitution raises
/// `Undefined` only where a zero is visible as built: a pole or a
/// logarithm of an unexpanded zero stays in the value, so the value's own
/// domain is decided as well.
fn defined_at(
    solver: &Solver<'_, '_>,
    form: Expr,
    unknown: Expr,
    member: Expr,
) -> Result<Truth, Error> {
    let ctx = solver.ctx;
    let Some(value) = build::substitute(ctx, form, &[(unknown, member)])? else {
        return Ok(Truth::False);
    };
    let mut result = Truth::True;
    for guard in verin_core_functions::generator_guards(ctx, &[value], &[])? {
        match requirement(ctx, guard)? {
            Truth::True => {}
            Truth::False => return Ok(Truth::False),
            Truth::Unknown | Truth::UnknownWith(_) => result = Truth::Unknown,
        }
    }
    Ok(result)
}

/// Whether one condition of a value's domain holds: from facts, else by
/// the exact zero tests for a base that must not vanish, and by an
/// enclosure for a value that must exist.
fn requirement(ctx: &Ctx<'_>, guard: Expr) -> Result<Truth, Error> {
    let known = build::decide(ctx, guard)?;
    if matches!(known, Truth::True | Truth::False) {
        return Ok(known);
    }
    let Some(&[left, right]) = builtin_arguments(ctx, guard, F::NotEqual)? else {
        return Ok(
            if build::defined_algebraic(ctx, guard)? || encloses(ctx, guard)? {
                Truth::True
            } else {
                Truth::Unknown
            },
        );
    };
    let difference = build::subtract(ctx, left, right)?;
    match build::algebraic_zero(ctx, difference)? {
        Truth::True => return Ok(Truth::False),
        Truth::False => return Ok(Truth::True),
        Truth::Unknown | Truth::UnknownWith(_) => {}
    }
    match classify(ctx, difference) {
        Ok(Zero::Yes) => Ok(Truth::False),
        Ok(Zero::No) => Ok(Truth::True),
        Ok(Zero::Symbolic) => Ok(Truth::Unknown),
        Err(error) if matches!(error.kind, ErrorKind::PrecisionNotReached) => Ok(Truth::Unknown),
        Err(error) => Err(error),
    }
}

/// Whether `condition` is `value = value` for a closed value with a
/// guaranteed enclosure, such as `W(1)`: only a defined value has one.
fn encloses(ctx: &Ctx<'_>, condition: Expr) -> Result<bool, Error> {
    let Some(&[left, right]) = builtin_arguments(ctx, condition, F::Equal)? else {
        return Ok(false);
    };
    if left != right {
        return Ok(false);
    }
    match evaluate_closed(ctx, left, 48) {
        Ok(ClosedEvaluation::Real(_) | ClosedEvaluation::Complex(_)) => Ok(true),
        Ok(ClosedEvaluation::Undecided | ClosedEvaluation::Unsupported) => Ok(false),
        Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => Ok(false),
        Err(error) => Err(error),
    }
}
