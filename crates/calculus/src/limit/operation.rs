//! The declared operation `limit(expression, variable, to, side)` and the
//! value it returns: the limit, a complete case split on a real
//! parameter's sign, `no_limit(...)` for a proved nonexistence, or the
//! unevaluated `limit(...)`.

use verin_core_functions::border::{Answer, Input, keeping};
use verin_kernel::{
    BuiltinFunction, Ctx, Error, Expr, Integer, NodeView, StandardDomain, SymbolOptions, Value,
};
use verin_rewriting::substitute_exact;

use super::admissible::{self, Approach};
use super::outcome::{Outcome, Stop};
use super::{Answer as LimitAnswer, NO_THEOREM, Problem, compute, conditions, heads, mentions};
use crate::series::point::{Point, Side};
use crate::series::requirements::nonzero_argument;

/// Case splits nest at most this deep; deeper ones stay unevaluated.
const SPLIT_DEPTH: u32 = 3;

/// `limit(expression, variable, to, side)`.
pub(crate) fn limit_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    keeping(ctx, arguments, limit)
}

fn limit(ctx: &Ctx<'_>, mut input: Input<'_>) -> Result<Answer, Error> {
    let arguments = input.arguments();
    let [
        Value::Expr(expression),
        Value::Expr(variable),
        to,
        Value::Text(side),
    ] = arguments
    else {
        return Err(crate::invalid(
            "expression",
            "limit takes an expression, a variable, to, and side",
        ));
    };
    if !matches!(ctx.view(*variable)?, NodeView::Symbol(_))
        || verin_sets::derivative_of::is_declared_function(ctx, *variable)?
    {
        return Err(crate::invalid(
            "variable",
            "limit takes the limit in a symbol, such as Symbol(\"x\")",
        ));
    }
    let Value::Expr(to) = to else {
        return Err(crate::invalid(
            "to",
            "limit needs to=: the point the variable approaches, such as to=0 or to=infinity",
        ));
    };
    let side = Side::from_name(side).ok_or_else(|| {
        crate::invalid(
            "side",
            format!("side must be one of \"both\", \"left\", or \"right\"; got \"{side}\""),
        )
    })?;
    let point = limit_point(ctx, *to, side)?;
    let facts = ctx.facts(*variable)?;
    let problem = Problem {
        variable: *variable,
        point,
        side,
        real_variable: facts.domain.standard.contains(StandardDomain::REALS),
        sequence: facts.domain.standard.contains(StandardDomain::INTEGERS),
    };
    if problem.sequence && matches!(point, Point::Finite(_)) {
        return Err(crate::invalid(
            "to",
            "an integer variable can only tend to infinity or -infinity: the integers have no other limit points",
        ));
    }
    let mut cites = Vec::new();
    let result = decide(ctx, *expression, *to, problem, 0, &mut cites)?;
    // `decide` answers for what holds only near the point. A condition on
    // the parameters alone must hold anyway: `x/y` has no limit at `y = 0`.
    input.bind(&[*variable]);
    let output = if heads::states_problem(ctx, result)? {
        let shown = [*expression, *to];
        input.attach_showing(ctx, result, &shown, "the head contains the whole problem")?
    } else if let Some(shown) = every_case_shows(ctx, &mut input, result)? {
        input.attach_showing(
            ctx,
            result,
            &shown,
            "every case states the conditions itself",
        )?
    } else {
        input.attach(ctx, result)?
    };
    let Value::Expr(result) = *output.value() else {
        return Err(Error::new(
            verin_kernel::ErrorKind::Internal,
            "internal error: a limit is no expression; please report this bug",
        ));
    };
    if ctx.recording() {
        if cites.contains(&NO_THEOREM) {
            cites.clear();
        }
        let mut theorems = Vec::new();
        for name in cites {
            crate::certificates::cite(&mut theorems, name);
        }
        crate::certificates::record_limit(ctx, arguments, *expression, result, theorems)?;
    }
    Ok(output)
}

/// Whether the cases of `result` need no condition beside them, as in
/// "`0` if `s ≠ 0`, otherwise the unevaluated limit": then what shows all
/// conditions, the expression and the point, stands for each case.
fn every_case_shows(
    ctx: &Ctx<'_>,
    input: &mut Input<'_>,
    result: Expr,
) -> Result<Option<Vec<Expr>>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(result)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Piecewise.id() {
        return Ok(None);
    }
    for &[value, test] in arguments.as_chunks::<2>().0 {
        if heads::states_problem(ctx, value)? {
            continue;
        }
        // The case is taken only where its test holds.
        let taken = ctx.guarded(value, &[test])?;
        if !input.conditions_beyond(ctx, &[taken])?.is_empty() {
            return Ok(None);
        }
    }
    let [Value::Expr(expression), _, Value::Expr(to), _] = input.arguments() else {
        return Ok(None);
    };
    Ok(Some(vec![*expression, *to]))
}

/// The point `to` names. `complex_infinity` is not a direction along
/// which this operation can approach.
fn limit_point(ctx: &Ctx<'_>, to: Expr, side: Side) -> Result<Point, Error> {
    let NodeView::Call {
        function,
        arguments: [],
    } = ctx.view(to)?
    else {
        return Ok(Point::Finite(to));
    };
    let point = if function == BuiltinFunction::Infinity.id() {
        Point::PositiveInfinity
    } else if function == BuiltinFunction::NegativeInfinity.id() {
        Point::NegativeInfinity
    } else if function == BuiltinFunction::ComplexInfinity.id() {
        return Err(crate::invalid(
            "to",
            "limits at complex_infinity (|x| → ∞ in every direction) are not supported yet: use to=infinity or to=-infinity, along the reals",
        ));
    } else {
        return Ok(Point::Finite(to));
    };
    if side != Side::Both {
        return Err(crate::invalid(
            "side",
            "at an infinity the variable approaches from the only side there is: leave side at \"both\"",
        ));
    }
    Ok(point)
}

/// The answer as a value, splitting on a real parameter's sign when that
/// decides it.
fn decide(
    ctx: &Ctx<'_>,
    e: Expr,
    to: Expr,
    problem: Problem,
    depth: u32,
    cites: &mut Vec<&'static str>,
) -> Result<Expr, Error> {
    let (value, guards) = match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (e, Vec::new()),
    };
    // Guards that do not mention the variable are the input's definedness
    // and stay on the answer; `u ≠ 0` guards that do hold near the point,
    // under conditions on the parameters in them (`(s·x)/(s·x)`).
    let mut kept = Vec::new();
    let mut near = Vec::new();
    for guard in guards {
        if !mentions(ctx, guard, problem.variable)? {
            kept.push(guard);
        } else {
            let found = match nonzero_argument(ctx, guard)? {
                Some(u) => conditions::nonzero_near(ctx, u, problem),
                None => Ok(None),
            };
            match found {
                Ok(Some(conditions)) => near.extend(conditions),
                Err(Stop::Error(error)) if super::outcome::is_fatal(&error) => return Err(error),
                Err(Stop::NeedsSign(parameter)) if depth < SPLIT_DEPTH => {
                    cites.push("Verin.Rules.limitCases");
                    return Ok(split(ctx, e, to, problem, parameter, depth, cites)?.0);
                }
                _ => {
                    let unevaluated = unevaluated(ctx, e, to, problem)?;
                    return crate::derivative::guard(ctx, unevaluated, &kept);
                }
            }
        }
    }
    let approach = if mentions(ctx, value, problem.variable)? {
        admissible::approach(ctx, problem)?
    } else {
        Approach::Possible
    };
    match approach {
        Approach::Possible => {}
        Approach::Under(condition) => near.push(condition),
        Approach::Impossible => {
            let unevaluated = unevaluated(ctx, e, to, problem)?;
            return crate::derivative::guard(ctx, unevaluated, &kept);
        }
    }
    let answer = compute(ctx, value, problem).and_then(|mut answer| {
        if near.is_empty() {
            return Ok(answer);
        }
        answer.conditions.append(&mut near);
        conditions::settle(ctx, answer)
    });
    let answer = match answer {
        Ok(answer) => {
            for cite in &answer.cites {
                if !cites.contains(cite) {
                    cites.push(cite);
                }
            }
            build(ctx, e, to, problem, answer)?
        }
        Err(Stop::Undecided) => unevaluated(ctx, e, to, problem)?,
        Err(Stop::NeedsSign(parameter)) if depth < SPLIT_DEPTH => {
            cites.push("Verin.Rules.limitCases");
            split(ctx, e, to, problem, parameter, depth, cites)?.0
        }
        Err(Stop::MayNeedSign(parameter)) if depth < SPLIT_DEPTH => {
            let before = cites.len();
            cites.push("Verin.Rules.limitCases");
            let (cases, decides) = split(ctx, e, to, problem, parameter, depth, cites)?;
            if decides {
                cases
            } else {
                cites.truncate(before);
                unevaluated(ctx, e, to, problem)?
            }
        }
        Err(Stop::NeedsSign(_) | Stop::MayNeedSign(_)) => unevaluated(ctx, e, to, problem)?,
        Err(Stop::Error(error)) if super::outcome::is_fatal(&error) => return Err(error),
        Err(Stop::Error(_)) => unevaluated(ctx, e, to, problem)?,
    };
    crate::derivative::guard(ctx, answer, &kept)
}

fn unevaluated(ctx: &Ctx<'_>, e: Expr, to: Expr, problem: Problem) -> Result<Expr, Error> {
    heads::unevaluated(ctx, e, problem.variable, to, problem.side)
}

/// The value of an answer, with its conditions as a piecewise value whose
/// otherwise branch is the unevaluated limit.
fn build(
    ctx: &Ctx<'_>,
    e: Expr,
    to: Expr,
    problem: Problem,
    answer: LimitAnswer,
) -> Result<Expr, Error> {
    let value = match &answer.outcome {
        Outcome::NoLimit(evidence) => {
            heads::no_limit(ctx, e, problem.variable, to, problem.side, evidence)?
        }
        outcome => outcome
            .infinity_or_value(ctx)?
            .expect("only no_limit has no value"),
    };
    if answer.conditions.is_empty() {
        return Ok(value);
    }
    let condition = match answer.conditions.as_slice() {
        [single] => *single,
        many => ctx.construct_builtin(BuiltinFunction::And, many)?,
    };
    let otherwise = unevaluated(ctx, e, to, problem)?;
    let truth = ctx.construct_builtin(BuiltinFunction::True, &[])?;
    ctx.construct_builtin(
        BuiltinFunction::Piecewise,
        &[value, condition, otherwise, truth],
    )
}

/// `Piecewise((L₊, a > 0), (L₀, a = 0), otherwise=L₋)`: each branch is the
/// limit with `a` replaced by a positive symbol, `0`, and a negative
/// symbol, then put back. Also whether one for a nonzero `a` is more than
/// the unevaluated limit.
fn split(
    ctx: &Ctx<'_>,
    e: Expr,
    to: Expr,
    problem: Problem,
    parameter: Expr,
    depth: u32,
    cites: &mut Vec<&'static str>,
) -> Result<(Expr, bool), Error> {
    let zero = ctx.integer(Integer::ZERO)?;
    let mut decides = false;
    let mut branches = Vec::with_capacity(6);
    for (index, (set, relation)) in [
        ("PositiveReals", BuiltinFunction::Greater),
        ("", BuiltinFunction::Equal),
        ("NegativeReals", BuiltinFunction::Less),
    ]
    .into_iter()
    .enumerate()
    {
        let replacement = if set.is_empty() {
            zero
        } else {
            let function = ctx.registry().function(set).ok_or_else(|| {
                Error::new(
                    verin_kernel::ErrorKind::Internal,
                    format!(
                        "internal error: the set '{set}' is not registered; please report this bug"
                    ),
                )
            })?;
            let domain = ctx.construct(function, &[])?;
            ctx.fresh_symbol(
                100 + 3 * depth + index as u32,
                SymbolOptions {
                    domain: Some(domain),
                    ..SymbolOptions::default()
                },
            )?
        };
        let substitute = |v: Expr| substitute_exact(ctx, v, &[(parameter, replacement)]);
        let branch = (|| -> Result<Expr, Error> {
            let e = substitute(e)?;
            let to = substitute(to)?;
            let point = match problem.point {
                Point::Finite(_) => Point::Finite(to),
                other => other,
            };
            let problem = Problem { point, ..problem };
            let value = decide(ctx, e, to, problem, depth + 1, cites)?;
            if set.is_empty() {
                Ok(value)
            } else {
                substitute_exact(ctx, value, &[(replacement, parameter)])
            }
        })();
        let value = match branch {
            Ok(value) => value,
            // The input is undefined for these parameter values (`1/a` at
            // `a = 0`): no branch is given there.
            Err(error) if matches!(error.kind, verin_kernel::ErrorKind::Undefined { .. }) => {
                continue;
            }
            Err(error) => return Err(error),
        };
        decides |= !set.is_empty() && !heads::is_unevaluated(ctx, value)?;
        let condition = ctx.construct_builtin(relation, &[parameter, zero])?;
        branches.push(value);
        branches.push(condition);
    }
    // With all three branches, the last condition (a < 0) is all that
    // remains for a real parameter: it becomes the otherwise branch.
    if branches.len() == 6 {
        let last = branches.len() - 1;
        branches[last] = ctx.construct_builtin(BuiltinFunction::True, &[])?;
    }
    let cases = ctx.construct_builtin(BuiltinFunction::Piecewise, &branches)?;
    Ok((cases, decides))
}
