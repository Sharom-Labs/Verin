//! `solve` against `equations.tsv`: listed solutions must be in the
//! returned set, listed others must not, and a finite set must hold
//! nothing else where the list is complete.

use verin::*;

use super::{Verdict, at, check, equal, parse, text, with_plain_ctx};

const TABLE: &str = include_str!("equations.tsv");
/// Integers tried for the parameter of a family of solutions.
const FAMILY: std::ops::RangeInclusive<i64> = -12..=12;

fn name(row: &[&'static str]) -> String {
    let &[_, domains, _, equations, parameter, ..] = row else {
        panic!("not a row: {row:?}");
    };
    format!("{equations}, {domains}, {parameter}")
}

/// `p1; p2`, each a tuple of values.
fn points(ctx: &Ctx<'_>, list: &str) -> Vec<Vec<Expr>> {
    list.split(';')
        .map(str::trim)
        .filter(|point| !point.is_empty())
        .map(|point| point.split(", ").map(|v| parse(ctx, v)).collect())
        .collect()
}

fn verdict(row: &[&'static str]) -> (Verdict, String) {
    let &[
        _,
        domains,
        unknowns,
        equations,
        parameter,
        members,
        others,
        _,
    ] = row
    else {
        panic!("not a row: {row:?}");
    };
    with_plain_ctx(|ctx| {
        for declaration in domains.split(", ").filter(|part| part.contains(": ")) {
            let (symbol, set) = declaration.split_once(": ").expect("name: set");
            let set = if set.starts_with("Interval") {
                "Interval(0, 1, false, false)"
            } else {
                set
            };
            ctx.symbol(
                symbol,
                SymbolOptions {
                    domain: Some(parse(ctx, set)),
                    ..Default::default()
                },
            )?;
        }
        let equations: Vec<String> = equations.split("; ").map(|e| format!("({e})")).collect();
        let unknowns: Vec<Expr> = unknowns.split(", ").map(|u| parse(ctx, u)).collect();
        let solution = ctx.force(ctx.solve(
            parse(ctx, &equations.join(" ∧ ")),
            &unknowns,
            SolveOptions::default(),
        )?)?;
        let got = text(ctx, solution);
        let (solution, conditions) = match ctx.view(solution)? {
            NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
            _ => (solution, Vec::new()),
        };
        let NodeView::Call { arguments, .. } = ctx.view(solution)? else {
            panic!("not a solution: {got}");
        };
        let mut set = guarded(ctx, arguments[2], &conditions)?;
        if !parameter.is_empty() {
            let (symbol, value) = parameter.split_once(" = ").expect("name = value");
            set = at(ctx, set, parse(ctx, symbol), parse(ctx, value))?;
        }
        // Every condition must hold: each row has an answer.
        let (set, conditions) = conditions_of(ctx, set)?;
        let mut verdict = Verdict::Right;
        for condition in conditions {
            verdict = verdict.max(match truth(ctx, condition)? {
                Some(true) => Verdict::Right,
                Some(false) => Verdict::Wrong,
                None => Verdict::Undecided,
            });
        }
        let (complete, members) = match members.split_once(' ') {
            Some((kind, members)) => (kind == "only", points(ctx, members)),
            None => (members == "only", Vec::new()),
        };
        for (points, wanted) in [(&members, true), (&points(ctx, others), false)] {
            for point in points {
                verdict = verdict.max(match contains(ctx, set, point)? {
                    Some(found) if found == wanted => Verdict::Right,
                    Some(_) => Verdict::Wrong,
                    None => Verdict::Undecided,
                });
            }
        }
        if complete {
            verdict = verdict.max(match elements(ctx, set)? {
                Some(found) => {
                    let known = |e: &Expr| members.iter().any(|m| same(ctx, *e, m));
                    if found.iter().all(known) {
                        Verdict::Right
                    } else {
                        Verdict::Wrong
                    }
                }
                None => Verdict::Undecided,
            });
        }
        Ok((verdict, got))
    })
}

/// `value` under `conditions` too.
fn guarded(ctx: &Ctx<'_>, value: Expr, conditions: &[Expr]) -> Result<Expr, Error> {
    if conditions.is_empty() {
        return Ok(value);
    }
    ctx.guarded(value, conditions)
}

/// The value without its conditions, and those.
fn conditions_of(ctx: &Ctx<'_>, e: Expr) -> Result<(Expr, Vec<Expr>), Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (e, Vec::new()),
    })
}

/// Whether a condition without free symbols holds, where that is decided.
fn truth(ctx: &Ctx<'_>, condition: Expr) -> Result<Option<bool>, Error> {
    let condition = ctx.force(condition)?;
    Ok(match head(ctx, condition)?.0.as_str() {
        "True" | "true" => Some(true),
        "False" | "false" => Some(false),
        _ => None,
    })
}

fn head(ctx: &Ctx<'_>, set: Expr) -> Result<(String, Vec<Expr>), Error> {
    Ok(match ctx.view(set)? {
        NodeView::Call {
            function,
            arguments,
        } => (function_name(ctx, function), arguments.to_vec()),
        NodeView::Function(function) => (function_name(ctx, function), Vec::new()),
        _ => (String::new(), Vec::new()),
    })
}

fn function_name(ctx: &Ctx<'_>, function: FunctionId) -> String {
    ctx.registry()
        .function_descriptor(function)
        .map(|descriptor| descriptor.name.to_string())
        .unwrap_or_default()
}

/// The members of a finite set.
fn elements(ctx: &Ctx<'_>, set: Expr) -> Result<Option<Vec<Expr>>, Error> {
    let (name, arguments) = head(ctx, set)?;
    Ok((name == "FiniteSet").then_some(arguments))
}

/// Whether the member `e` (a tuple for several unknowns) is `point`.
fn same(ctx: &Ctx<'_>, e: Expr, point: &[Expr]) -> bool {
    match point {
        [value] => equal(ctx, e, *value),
        _ => {
            let NodeView::Call { arguments, .. } = ctx.view(e).unwrap() else {
                return false;
            };
            arguments.len() == point.len()
                && arguments.iter().zip(point).all(|(&a, &b)| equal(ctx, a, b))
        }
    }
}

/// Whether `point` is in `set`; `None` where the set doesn't say.
fn contains(ctx: &Ctx<'_>, set: Expr, point: &[Expr]) -> Result<Option<bool>, Error> {
    let (name, arguments) = head(ctx, set)?;
    Ok(match name.as_str() {
        "FiniteSet" => Some(arguments.iter().any(|&e| same(ctx, e, point))),
        "union" => {
            let mut found = Some(false);
            for part in arguments {
                match contains(ctx, part, point)? {
                    Some(true) => return Ok(Some(true)),
                    Some(false) => {}
                    None => found = None,
                }
            }
            found
        }
        "Complexes" => Some(true),
        "ImageSet" if arguments.len() == 2 => {
            let mut found = false;
            for n in FAMILY {
                let member = at(
                    ctx,
                    arguments[0],
                    arguments[1],
                    ctx.integer(Integer::from_i64(n))?,
                )?;
                found |= same(ctx, member, point);
            }
            Some(found)
        }
        _ => None,
    })
}

/// Regular tier: short rows.
#[test]
fn an_exponential_has_no_zero() {
    check(TABLE, name, verdict, |name| name.starts_with("exp(x) = 0,"));
}

#[test]
fn an_exponential_factor_has_no_zero() {
    check(TABLE, name, verdict, |name| {
        name.starts_with("x*exp(x) = 0,")
    });
}

#[test]
fn domains() {
    check(TABLE, name, verdict, |name| {
        name.starts_with("exp(x) - 1 = 0,") || name.starts_with("x^2 - 2 = 0,")
    });
}

#[test]
#[ignore = "slow: the whole table"]
fn no_solution_of_the_table_is_wrong() {
    check(TABLE, name, verdict, |_| true);
}
