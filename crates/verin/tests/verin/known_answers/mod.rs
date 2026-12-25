//! Limits and equations whose answers are known without this program
//! (asymptotic formulas, identities, substitution), compared by value. An
//! answer may stay undecided, and the count of those is printed; it may
//! never be wrong. The tables state the answers in mathematical terms, so a
//! change of form is no difference.

mod equations;
mod limits;

use std::sync::Arc;

use verin::*;

/// What the comparison of one answer gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Verdict {
    Right,
    Undecided,
    Wrong,
}

fn parse(ctx: &Ctx<'_>, text: &str) -> Expr {
    ctx.parse(text, ParseOptions::default())
        .unwrap_or_else(|error| panic!("{text}: {error}"))
}

fn text(ctx: &Ctx<'_>, e: Expr) -> String {
    ctx.to_text(e, ToTextOptions::default()).unwrap()
}

/// Runs `body` in a fresh workspace, not measured.
fn with_plain_ctx<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    Workspace::new(verin::registry())
        .run(Arc::new(Settings::default()), &Run::unlimited(), body)
        .unwrap()
}

/// The rows of a table: tab-separated fields, `#` starts a comment.
fn rows(table: &'static str) -> impl Iterator<Item = Vec<&'static str>> {
    table
        .lines()
        .filter(|line| !line.starts_with('#') && !line.is_empty())
        .map(|line| line.split('\t').collect())
}

/// Checks the rows whose expression `wanted` accepts: none may be wrong,
/// and only those marked `open` may be undecided.
fn check(
    table: &'static str,
    name: fn(&[&'static str]) -> String,
    verdict: fn(&[&'static str]) -> (Verdict, String),
    wanted: impl Fn(&str) -> bool,
) {
    let (mut failures, mut undecided, mut decided, mut count) =
        (String::new(), String::new(), String::new(), 0);
    for row in rows(table) {
        let name = name(&row);
        if !wanted(&name) {
            continue;
        }
        count += 1;
        let (verdict, got) = verdict(&row);
        let line = format!("{name}: {got}\n");
        match (verdict, row[0]) {
            (Verdict::Wrong, _) => failures.push_str(&format!("wrong: {line}")),
            (Verdict::Undecided, "open") => undecided.push_str(&line),
            (Verdict::Undecided, _) => failures.push_str(&format!("undecided: {line}")),
            (Verdict::Right, "open") => decided.push_str(&line),
            (Verdict::Right, _) => {}
        }
    }
    assert!(count > 0, "no rows");
    println!(
        "{count} rows, {} undecided:\n{undecided}now decided:\n{decided}",
        undecided.lines().count()
    );
    assert!(failures.is_empty(), "\n{failures}");
}

/// Whether two numbers are equal to about twenty digits. Panics when they
/// can't be evaluated: then the row compares nothing.
fn equal(ctx: &Ctx<'_>, a: Expr, b: Expr) -> bool {
    if a == b {
        return true;
    }
    let integer = |n| ctx.integer(Integer::from_i64(n)).unwrap();
    let difference = ctx.add(a, ctx.multiply(integer(-1), b).unwrap()).unwrap();
    ["real_part", "imaginary_part"].into_iter().all(|part| {
        let function = ctx.registry().function(part).unwrap();
        let part = ctx.construct(function, &[difference]).unwrap();
        // One plus the part: a
        // difference of zero has no relative precision.
        let (low, high) = bounds(ctx, ctx.add(integer(1), part).unwrap());
        let near =
            |numerator| Rational::from_i128_ratio(numerator, 100_000_000_000_000_000_000).unwrap();
        low > near(99_999_999_999_999_999_999) && high < near(100_000_000_000_000_000_001)
    })
}

/// Bounds of the closed real `e`.
fn bounds(ctx: &Ctx<'_>, e: Expr) -> (Rational, Rational) {
    let exact = |e: Expr| match ctx.view(e).unwrap() {
        NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
        NodeView::Rational(q) => Some(q.clone()),
        _ => None,
    };
    if let Some(value) = exact(e) {
        return (value.clone(), value);
    }
    let options = NumericOptions {
        bits: Some(Integer::from_i64(80)),
        ..Default::default()
    };
    let value = ctx
        .numeric(e, options)
        .unwrap_or_else(|error| panic!("{}: {error}", text(ctx, e)));
    let interval = ctx.enclosure(value, EnclosureOptions::default()).unwrap();
    let NodeView::Call { arguments, .. } = ctx.view(interval).unwrap() else {
        panic!("not an interval: {}", text(ctx, interval));
    };
    let bound = |e| exact(e).expect("a rational bound");
    (bound(arguments[0]), bound(arguments[1]))
}

/// `e` with `symbol` replaced by `value`, evaluated.
fn at(ctx: &Ctx<'_>, e: Expr, symbol: Expr, value: Expr) -> Result<Expr, Error> {
    ctx.force(ctx.substitute(e, &[(symbol, value)], SubstituteOptions::default())?)
}
