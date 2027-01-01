//! `limit`: values, infinities, case splits, proved nonexistence, and the
//! unevaluated form.

mod cases;
mod certificates;
mod complex_exponents;
mod cut_sides;
mod declared_sets;
mod growth;
mod gruntz;
mod logarithms;
mod nonexistence;
mod parameters;
mod properties;
mod unevaluated;
mod values;

use crate::engine::*;

use crate::support::{declare, parse, text, with_ctx};

/// The limit of `input` in `x`, with `symbols` declared first.
pub fn limit_in(ctx: &Ctx<'_>, input: &str, to: &str, side: LimitSide) -> Result<Expr, Error> {
    let e = parse(ctx, input);
    let x = parse(ctx, "x");
    let options = LimitOptions {
        to: Some(parse(ctx, to)),
        side,
        ..Default::default()
    };
    ctx.force(ctx.limit(e, x, options)?)
}

/// The limit of `input` in `x` as text, with `symbols` declared first.
pub fn limit_declared(symbols: &[(&str, &str)], input: &str, to: &str, side: LimitSide) -> String {
    with_ctx(|ctx| {
        declare(ctx, symbols);
        let result = limit_in(ctx, input, to, side)?;
        Ok(text(ctx, result))
    })
}

/// The two-sided limit along a complex `x`.
pub fn limit(input: &str, to: &str) -> String {
    limit_declared(&[], input, to, LimitSide::Both)
}

/// The one-sided limit along a complex `x` (the path is real).
pub fn one_sided(input: &str, to: &str, side: LimitSide) -> String {
    limit_declared(&[], input, to, side)
}

/// The limit along a real `x`.
pub fn real_limit(input: &str, to: &str, side: LimitSide) -> String {
    limit_declared(&[("x", "Reals")], input, to, side)
}

/// Checks a table of `(input, to, side, answer)` along a real `x`, listing
/// every row that differs.
pub fn wrong(rows: &[(&str, &str, LimitSide, &str)]) {
    let mut differences = String::new();
    for &(input, to, side, answer) in rows {
        let got = real_limit(input, to, side);
        if got != answer {
            differences.push_str(&format!("{input} at {to}: {got}, not {answer}\n"));
        }
    }
    assert!(differences.is_empty(), "{differences}");
}
