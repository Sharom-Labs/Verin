//! `limit` against `limits.tsv`.

use verin::*;

use super::{Verdict, at, check, equal, parse, text, with_plain_ctx};

const TABLE: &str = include_str!("limits.tsv");

fn name(row: &[&'static str]) -> String {
    let &[_, to, side, expression, ..] = row else {
        panic!("not a row: {row:?}");
    };
    format!("{expression} at {to} ({side})")
}

fn verdict(row: &[&'static str]) -> (Verdict, String) {
    let &[_, to, side, expression, answer, _] = row else {
        panic!("not a row: {row:?}");
    };
    with_plain_ctx(|ctx| {
        let domain = Some(parse(ctx, "Reals"));
        let real = |name: &str| {
            ctx.symbol(
                name,
                SymbolOptions {
                    domain,
                    ..Default::default()
                },
            )
        };
        let x = real("x")?;
        let s = real("s")?;
        let options = LimitOptions {
            to: Some(parse(ctx, to)),
            side: match side {
                "left" => LimitSide::Left,
                "right" => LimitSide::Right,
                _ => LimitSide::Both,
            },
            ..Default::default()
        };
        let got = ctx.force(ctx.limit(parse(ctx, expression), x, options)?)?;
        let mut verdict = Verdict::Right;
        for case in answer.split("; ") {
            let case = match case.strip_prefix("s=") {
                Some(case) => {
                    let (value, answer) = case.split_once(": ").expect("s=value: answer");
                    let (value, excluded) = match value.strip_suffix('?') {
                        Some(value) => (value, true),
                        None => (value, false),
                    };
                    let verdict = match at(ctx, got, s, parse(ctx, value)) {
                        Ok(got) => compare(ctx, got, answer),
                        // The answer says it is undefined there.
                        Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => {
                            if answer == "undefined" {
                                Verdict::Right
                            } else {
                                Verdict::Wrong
                            }
                        }
                        Err(error) => return Err(error),
                    };
                    match verdict {
                        Verdict::Undecided if excluded => Verdict::Right,
                        verdict => verdict,
                    }
                }
                None => compare(ctx, got, case),
            };
            verdict = verdict.max(case);
        }
        Ok((verdict, text(ctx, got)))
    })
}

fn compare(ctx: &Ctx<'_>, got: Expr, answer: &str) -> Verdict {
    let shown = text(ctx, got);
    if shown.replace("no_limit(", "").contains("limit(") {
        return Verdict::Undecided;
    }
    let infinities = [
        ("infinity", "∞"),
        ("-infinity", "-∞"),
        ("complex_infinity", "complex_infinity"),
    ];
    let right = if answer == "undefined" {
        false
    } else if answer == "no_limit" {
        shown.starts_with("no_limit(")
    } else if let Some((_, symbol)) = infinities.iter().find(|(name, _)| *name == answer) {
        shown == *symbol
    } else {
        !infinities.iter().any(|(_, symbol)| shown == *symbol)
            && !shown.starts_with("no_limit(")
            && equal(ctx, got, parse(ctx, answer))
    };
    if right {
        Verdict::Right
    } else {
        Verdict::Wrong
    }
}

/// Regular tier: one or two short rows of every kind.
fn row(start: &str) {
    check(TABLE, name, verdict, |name| name.starts_with(start));
}

#[test]
fn growth() {
    row("sinh(x)*exp(-x) at");
}

#[test]
fn poles_far_out() {
    row("exp(-x)/sin(x) at");
}

#[test]
fn zeros_far_out() {
    row("exp(-2*x)/(exp(exp(-x)*sin(x)) - 1) at");
}

#[test]
fn parameters_that_may_vanish() {
    check(TABLE, name, verdict, |name| {
        ["1/(s*x + 1) at", "x^2/(s*x + x^2) at"]
            .iter()
            .any(|row| name.starts_with(row))
    });
}

#[test]
fn sides_of_a_cut() {
    check(TABLE, name, verdict, |name| {
        ["log(-1 - I*x) at", "sqrt(-4 - I*x) at"]
            .iter()
            .any(|row| name.starts_with(row))
    });
}

#[test]
#[ignore = "slow: the whole table"]
fn no_limit_of_the_table_is_wrong() {
    check(TABLE, name, verdict, |_| true);
}
