//! Reading a solution: the operations behind the `Solution` and `Case`
//! accessors (structural reads, no solving). Each takes a solution value,
//! the result of `solve`, or one case of it from `solution_cases`.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView, Truth, Value};

use crate::build;
use crate::value::{self, Case, Parts};

fn read(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Parts, Error> {
    let Some(Value::Expr(e)) = arguments.first() else {
        return Err(crate::invalid("expression", "expected a Solution"));
    };
    value::parts(ctx, ctx.force(*e)?)?.ok_or_else(|| {
        crate::invalid(
            "expression",
            "expected a Solution (the value solve returns)",
        )
    })
}

fn list(items: impl IntoIterator<Item = Expr>) -> Value {
    Value::List(items.into_iter().map(Value::Expr).collect())
}

/// One case alone, or an error naming the cases.
fn single_case(parts: &Parts, wanted: &str) -> Result<Case, Error> {
    match parts.cases.as_slice() {
        [case] => Ok(*case),
        cases => Err(crate::invalid(
            "solution",
            format!(
                "the solution is split into {} cases; use .cases (or .when(...)) for {wanted}",
                cases.len()
            ),
        )),
    }
}

/// `[[condition, solution of that case alone], ...]`.
pub(crate) fn cases_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let parts = read(ctx, arguments)?;
    let always = build::truth(ctx, true)?;
    let mut items = Vec::with_capacity(parts.cases.len());
    for case in &parts.cases {
        let alone = Case {
            condition: always,
            set: case.set,
        };
        let mut one = value::solution(ctx, &parts.equations, &parts.unknowns, &[alone])?;
        if !parts.guards.is_empty() {
            one = ctx.guarded(one, &parts.guards)?;
        }
        items.push(list([case.condition, one]));
    }
    Ok(Value::List(items))
}

pub(crate) fn unknowns_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    Ok(list(read(ctx, arguments)?.unknowns))
}

/// Where the equations are defined: the guards, joined (`true` when none).
pub(crate) fn definedness_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let parts = read(ctx, arguments)?;
    let condition = match parts.guards.as_slice() {
        [] => build::truth(ctx, true)?,
        [guard] => *guard,
        guards => ctx.construct_builtin(BuiltinFunction::And, guards)?,
    };
    Ok(Value::Expr(condition))
}

/// The finite solutions in order, each its values in the unknowns' order.
pub(crate) fn values_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let parts = read(ctx, arguments)?;
    let case = single_case(&parts, "the solutions of each")?;
    let Some(members) = finite_members(ctx, case.set)? else {
        return Err(crate::invalid(
            "solution",
            "the solution is infinite or not found in full; use .solution_set",
        ));
    };
    let mut items = Vec::with_capacity(members.len());
    for member in members {
        items.push(list(value::element_values(
            ctx,
            member,
            parts.unknowns.len(),
        )?));
    }
    Ok(Value::List(items))
}

/// Whether there are finitely many solutions: unknown when part of the
/// answer is unsolved, or a family is restricted by more than excluded
/// points (`x = 2` leaves one member); for cases, whether every case is
/// finite.
pub(crate) fn is_finite_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let parts = read(ctx, arguments)?;
    let mut result = Truth::True;
    for case in &parts.cases {
        for part in value::union_parts(ctx, case.set)? {
            if value::is_unsolved(ctx, part)? || may_thin(ctx, part)? {
                result = Truth::Unknown;
            } else if value::finite_members(ctx, part)?.is_none() {
                return Ok(Value::Truth(Truth::False));
            }
        }
    }
    Ok(Value::Truth(result))
}

/// Whether a family's restriction could leave finitely many members. A
/// conjunction of `≠` only takes out points.
fn may_thin(ctx: &Ctx<'_>, set: Expr) -> Result<bool, Error> {
    let Some((_, Some(restriction))) = value::image_parts(ctx, set)? else {
        return Ok(false);
    };
    let parts = build::builtin_arguments(ctx, restriction, BuiltinFunction::And)?
        .unwrap_or(std::slice::from_ref(&restriction));
    for &part in parts {
        if !build::is_builtin(ctx, part, BuiltinFunction::NotEqual)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The symbols a case's one family ranges over, split into the user's
/// unknowns (free unknowns) and the solver's (introduced symbols).
fn family(ctx: &Ctx<'_>, parts: &Parts) -> Result<Option<(Expr, Vec<Expr>)>, Error> {
    let case = single_case(parts, "each case's family")?;
    let sets = value::union_parts(ctx, case.set)?;
    let [set] = sets.as_slice() else {
        return Ok(None);
    };
    if let Some(members) = value::finite_members(ctx, *set)? {
        return Ok(match members.as_slice() {
            [element] => Some((*element, Vec::new())),
            _ => None,
        });
    }
    if let Some((arguments, restriction)) = value::image_parts(ctx, *set)? {
        let element = if let Some(condition) = restriction {
            ctx.guarded(arguments[0], &[condition])?
        } else {
            arguments[0]
        };
        return Ok(Some((element, arguments[1..].to_vec())));
    }
    Ok(None)
}

fn symbols_operation(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    unknowns_wanted: bool,
) -> Result<Value, Error> {
    let parts = read(ctx, arguments)?;
    let mut symbols = Vec::new();
    for case in &parts.cases {
        for set in value::union_parts(ctx, case.set)? {
            if let Some((arguments, _)) = value::image_parts(ctx, set)? {
                for &symbol in &arguments[1..] {
                    if parts.unknowns.contains(&symbol) == unknowns_wanted
                        && !symbols.contains(&symbol)
                    {
                        symbols.push(symbol);
                    }
                }
            }
        }
    }
    Ok(list(symbols))
}

pub(crate) fn free_unknowns_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    symbols_operation(ctx, arguments, true)
}

pub(crate) fn introduced_symbols_operation(
    ctx: &Ctx<'_>,
    arguments: &[Value],
) -> Result<Value, Error> {
    symbols_operation(ctx, arguments, false)
}

/// The one family as `[[unknown, value], ...]` for the solved unknowns
/// (free unknowns have no value).
pub(crate) fn general_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let parts = read(ctx, arguments)?;
    let Some((element, symbols)) = family(ctx, &parts)? else {
        return Err(crate::invalid(
            "solution",
            "the solution needs several families (or is not found in full); use .solution_set",
        ));
    };
    let (element, conditions) = match ctx.view(element)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (element, &[][..]),
    };
    let values = value::element_values(ctx, element, parts.unknowns.len())?;
    let mut items = Vec::with_capacity(values.len());
    for (&unknown, value) in parts.unknowns.iter().zip(values) {
        if !symbols.contains(&unknown) {
            items.push(list([unknown, ctx.guarded(value, conditions)?]));
        }
    }
    Ok(Value::List(items))
}

/// The answer set: the set, or a piecewise value of sets for cases.
pub(crate) fn set_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let parts = read(ctx, arguments)?;
    Ok(Value::Expr(value::cases_value(ctx, &parts.cases)?))
}

fn finite_members(ctx: &Ctx<'_>, set: Expr) -> Result<Option<Vec<Expr>>, Error> {
    let parts = value::union_parts(ctx, set)?;
    match parts.as_slice() {
        [part] => value::finite_members(ctx, *part),
        _ => Ok(None),
    }
}

/// No implicit function relation is produced by algebraic solving. Never
/// drop an unsupported region while exposing the already explicit branches.
pub(crate) fn explicit_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    read(ctx, args)?;
    let Value::Expr(e) = args[0] else {
        unreachable!()
    };
    Ok(Value::Expr(ctx.force(e)?))
}
