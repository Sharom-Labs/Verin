//! Following the unknowns' domains: a symbol declared real is solved over
//! the reals, one in another set only gets solutions in that set.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView, Truth};

use crate::build;
use crate::operation::Solver;
use crate::value::{self, Case};

/// Where an unknown's solutions are sought.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Domain {
    Complexes,
    Reals,
    /// Any other declared set: candidates are kept only where membership
    /// is decided.
    Other(Expr),
}

pub(crate) fn of(ctx: &Ctx<'_>, unknown: Expr) -> Result<Domain, Error> {
    let NodeView::Symbol(id) = ctx.view(unknown)? else {
        return Ok(Domain::Complexes);
    };
    let Some(set) = ctx.symbol_definition(id)?.domain else {
        return Ok(Domain::Complexes);
    };
    Ok(if build::is_call(ctx, set, "Complexes")? {
        Domain::Complexes
    } else if build::is_call(ctx, set, "Reals")? {
        Domain::Reals
    } else {
        Domain::Other(set)
    })
}

/// Whether every unknown is complex or real.
pub(crate) fn all_standard(ctx: &Ctx<'_>, unknowns: &[Expr]) -> Result<bool, Error> {
    for &unknown in unknowns {
        if let Domain::Other(_) = of(ctx, unknown)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The condition that `value` lies in `unknown`'s domain (`true` for the
/// complex numbers: every value built is a finite complex number).
pub(crate) fn membership(ctx: &Ctx<'_>, value: Expr, unknown: Expr) -> Result<Expr, Error> {
    if let Some(condition) = verin_rewriting::unit_hooks::solution_membership(ctx, value, unknown)?
    {
        return Ok(condition);
    }
    let set = match of(ctx, unknown)? {
        Domain::Complexes => return build::truth(ctx, true),
        Domain::Reals => build::call(ctx, "Reals", &[])?,
        Domain::Other(set) => set,
    };
    ctx.construct_builtin(BuiltinFunction::Element, &[value, set])
}

/// Whether `value` is in `unknown`'s domain, from facts.
pub(crate) fn admits(ctx: &Ctx<'_>, value: Expr, unknown: Expr) -> Result<Truth, Error> {
    let condition = membership(ctx, value, unknown)?;
    build::decide(ctx, condition)
}

/// Decides a membership condition: from facts, or for a set of real numbers
/// of one sign by enclosing the value (`log(1/2) ∈ PositiveReals`).
fn decide(ctx: &Ctx<'_>, condition: Expr) -> Result<Truth, Error> {
    let known = build::decide(ctx, condition)?;
    if matches!(known, Truth::True | Truth::False) {
        return Ok(known);
    }
    let Some(&[value, set]) = build::builtin_arguments(ctx, condition, BuiltinFunction::Element)?
    else {
        return Ok(known);
    };
    for (name, order) in [
        ("PositiveReals", BuiltinFunction::Greater),
        ("NonnegativeReals", BuiltinFunction::GreaterOrEqual),
        ("NegativeReals", BuiltinFunction::Less),
        ("NonpositiveReals", BuiltinFunction::LessOrEqual),
    ] {
        if build::is_call(ctx, set, name)? {
            let zero = build::integer(ctx, 0)?;
            return build::decide_real_order(ctx, ctx.construct_builtin(order, &[value, zero])?);
        }
    }
    Ok(known)
}

/// `cases` with every solution outside the unknowns' domains removed.
/// A finite set of one solution whose membership is not decided splits
/// into the case where it is a member and the case where it is not; a
/// family whose solved values are not decided members, or several such
/// solutions, become unsolved.
pub(crate) fn restrict(
    solver: &Solver<'_, '_>,
    cases: Vec<Case>,
    forms: &[Expr],
    unknowns: &[Expr],
) -> Result<Vec<Case>, Error> {
    let ctx = solver.ctx;
    let mut complex = true;
    for &unknown in unknowns {
        complex &= of(ctx, unknown)? == Domain::Complexes;
    }
    if complex {
        return Ok(cases);
    }
    let mut result = Vec::new();
    for case in cases {
        let mut members = Vec::new();
        let mut sets = Vec::new();
        let mut undecided = Vec::new();
        let mut unsolved = false;
        // What the case already assumes was split on before.
        let assumed = match build::builtin_arguments(ctx, case.condition, BuiltinFunction::And)? {
            Some(parts) => parts.to_vec(),
            None => vec![case.condition],
        };
        for part in value::union_parts(ctx, case.set)? {
            if let Some(candidates) = value::finite_members(ctx, part)? {
                for member in candidates {
                    match member_condition(ctx, member, unknowns)? {
                        Some(condition) => match decide(ctx, condition)? {
                            Truth::True => members.push(member),
                            Truth::False => {}
                            _ if assumed.contains(&condition) => members.push(member),
                            Truth::Unknown | Truth::UnknownWith(_) => {
                                undecided.push((member, condition))
                            }
                        },
                        None => unsolved = true,
                    }
                }
            } else if value::is_unsolved(ctx, part)? {
                sets.push(part);
            } else {
                // A family: its symbols range over their own domains; the
                // solved values must be members for every choice.
                let element = match ctx.view(part)? {
                    NodeView::Call { arguments, .. } => arguments[0],
                    _ => part,
                };
                match member_condition(ctx, element, unknowns)? {
                    Some(condition) if build::decide(ctx, condition)? == Truth::True => {
                        sets.push(part);
                    }
                    _ => unsolved = true,
                }
            }
        }
        if unsolved || undecided.len() > 1 {
            result.push(Case {
                condition: case.condition,
                set: solver.unsolved_set(forms, unknowns)?,
            });
            continue;
        }
        let set_of = |extra: Option<Expr>| -> Result<Expr, Error> {
            let mut all = members.clone();
            all.extend(extra);
            let mut parts = vec![value::finite_set(ctx, &all)?];
            parts.extend_from_slice(&sets);
            value::union(ctx, &parts)
        };
        match undecided.first() {
            None => result.push(Case {
                condition: case.condition,
                set: set_of(None)?,
            }),
            Some(&(member, condition)) => {
                let inside = build::conjunction(ctx, &[case.condition, condition])?;
                let negated = ctx.construct_builtin(BuiltinFunction::Not, &[condition])?;
                let outside = build::conjunction(ctx, &[case.condition, negated])?;
                if let Some(condition) = inside {
                    result.push(Case {
                        condition,
                        set: set_of(Some(member))?,
                    });
                }
                if let Some(condition) = outside {
                    result.push(Case {
                        condition,
                        set: set_of(None)?,
                    });
                }
            }
        }
    }
    Ok(result)
}

/// The condition that every value of a solution is in its unknown's
/// domain, or `None` when the solution is not a tuple of the right size.
fn member_condition(
    ctx: &Ctx<'_>,
    element: Expr,
    unknowns: &[Expr],
) -> Result<Option<Expr>, Error> {
    let Ok(values) = value::element_values(ctx, element, unknowns.len()) else {
        return Ok(None);
    };
    let mut parts = Vec::with_capacity(values.len());
    for (&v, &unknown) in values.iter().zip(unknowns) {
        if v == unknown {
            continue;
        }
        parts.push(membership(ctx, v, unknown)?);
    }
    Ok(Some(match build::conjunction(ctx, &parts)? {
        Some(condition) => condition,
        None => build::truth(ctx, false)?,
    }))
}
