use std::sync::Arc;

use crate::engine::*;

/// Runs `body` in a fresh, measured workspace on the process registry.
pub fn with_ctx<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    let test = verin_test_support::start();
    let workspace = Workspace::new(crate::engine::registry());
    test.track_engine_memory(workspace.engine_memory());
    let run = Run::unlimited();
    let result = workspace
        .run(Arc::new(Settings::default()), &run, body)
        .unwrap();
    drop(workspace);
    test.finish();
    result
}

/// Runs `body` in a fresh workspace without measuring (property tests).
pub fn with_plain_ctx<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    let workspace = Workspace::new(crate::engine::registry());
    let run = Run::unlimited();
    workspace
        .run(Arc::new(Settings::default()), &run, body)
        .unwrap()
}

pub fn parse(ctx: &Ctx<'_>, text: &str) -> Expr {
    ctx.parse(text, ParseOptions::default()).unwrap()
}

pub fn text(ctx: &Ctx<'_>, e: Expr) -> String {
    ctx.to_text(e, ToTextOptions::default()).unwrap()
}

/// Declares each `(name, set)` symbol, so parsing reuses it.
pub fn declare(ctx: &Ctx<'_>, symbols: &[(&str, &str)]) {
    for &(name, set) in symbols {
        let options = SymbolOptions {
            domain: Some(parse(ctx, set)),
            ..SymbolOptions::default()
        };
        ctx.symbol(name, options).unwrap();
    }
}

pub fn method(name: &str) -> SolveMethod {
    match name {
        "lu" => SolveMethod::Lu,
        "resultant" => SolveMethod::Resultant,
        "separable" => SolveMethod::Separable,
        "gauss" => SolveMethod::Gauss,
        "groebner" => SolveMethod::Groebner,
        "polynomial" => SolveMethod::Polynomial,
        "inverse" => SolveMethod::Inverse,
        _ => SolveMethod::Auto,
    }
}

/// `input` solved for the comma-separated `unknowns` with `method`.
pub fn solve_with(
    ctx: &Ctx<'_>,
    input: &str,
    unknowns: &str,
    method_name: &str,
) -> Result<Expr, Error> {
    let e = parse(ctx, input);
    let unknowns: Vec<Expr> = unknowns
        .split(',')
        .filter(|u| !u.trim().is_empty())
        .map(|u| parse(ctx, u.trim()))
        .collect();
    let result = ctx.solve(
        e,
        &unknowns,
        SolveOptions {
            method: method(method_name),
            ..Default::default()
        },
    )?;
    ctx.force(result)
}

/// The text of the cases of `input` solved for `unknowns`, with `symbols`
/// declared first: `solution(...)` without its equations and unknowns.
pub fn solved_declared(symbols: &[(&str, &str)], input: &str, unknowns: &str) -> String {
    with_ctx(|ctx| {
        declare(ctx, symbols);
        let result = solve_with(ctx, input, unknowns, "auto")?;
        Ok(cases_text(ctx, result))
    })
}

pub fn solved(input: &str, unknowns: &str) -> String {
    solved_declared(&[], input, unknowns)
}

/// The text of a solution's third argument (its cases), with its guards.
pub fn cases_text(ctx: &Ctx<'_>, solution: Expr) -> String {
    let (value, guards) = match ctx.view(solution).unwrap() {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (solution, Vec::new()),
    };
    let NodeView::Call { arguments, .. } = ctx.view(value).unwrap() else {
        panic!("not a solution: {}", text(ctx, solution));
    };
    let mut out = text(ctx, arguments[2]);
    for guard in guards {
        out.push_str(&format!("  [{}]", text(ctx, guard)));
    }
    out
}

/// The evidence the `solve` checker gives for `input` solved for
/// `unknowns` (with `symbols` declared first).
pub fn evidence(symbols: &[(&str, &str)], input: &str, unknowns: &str) -> EvidenceLevel {
    evidence_and_empty(symbols, input, unknowns).0
}

/// Check the actual answer once, distinguishing the absence of members
/// (for which a member-only checker must return no evidence).
pub fn evidence_and_empty(
    symbols: &[(&str, &str)],
    input: &str,
    unknowns: &str,
) -> (EvidenceLevel, bool) {
    with_plain_ctx(|ctx| {
        declare(ctx, symbols);
        let e = parse(ctx, input);
        let list: Vec<Value> = unknowns
            .split(',')
            .filter(|u| !u.trim().is_empty())
            .map(|u| Value::Expr(parse(ctx, u.trim())))
            .collect();
        let result = solve_with(ctx, input, unknowns, "auto")?;
        let check = ctx.registry().checkers(ctx.operation("solve").unwrap())[0];
        let empty = matches!(ctx.view(result)?,NodeView::Call{arguments:&[_,_,set],..}
            if matches!(ctx.view(set)?,NodeView::Call{function,arguments:[]} if Some(function)==ctx.registry().function("FiniteSet")));
        let level = check(
            ctx,
            &[
                Value::Expr(e),
                Value::List(list),
                Value::Text("auto".into()),
            ],
            &Value::Expr(result),
        )?;
        Ok((level, empty))
    })
}

/// The checker's verdict on `answer` (the solution of another input)
/// claimed as the solution of `input`: `Err` when it is refuted.
pub fn check_answer(input: &str, unknowns: &str, answer: &str) -> Result<EvidenceLevel, Error> {
    with_plain_ctx(|ctx| {
        let e = parse(ctx, input);
        let list: Vec<Value> = unknowns
            .split(',')
            .map(|u| Value::Expr(parse(ctx, u.trim())))
            .collect();
        let result = solve_with(ctx, answer, unknowns, "auto")?;
        let check = ctx.registry().checkers(ctx.operation("solve").unwrap())[0];
        Ok(check(
            ctx,
            &[
                Value::Expr(e),
                Value::List(list),
                Value::Text("auto".into()),
            ],
            &Value::Expr(result),
        ))
    })
}

/// Whether `input` solved for `unknowns` is complete.
pub fn complete(input: &str, unknowns: &str) -> bool {
    with_ctx(|ctx| {
        let result = solve_with(ctx, input, unknowns, "auto")?;
        verin_rewriting::is_complete(ctx, result)
    })
}
