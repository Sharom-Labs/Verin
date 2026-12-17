//! `limit`: values, infinities, case splits, proved nonexistence, and the
//! unevaluated form.

mod exploration;

use cedar::*;

use crate::support::{declare, parse, text, with_ctx};

/// The limit of `input` in `x` as text, with `symbols` declared first.
pub fn limit_declared(symbols: &[(&str, &str)], input: &str, to: &str, side: LimitSide) -> String {
    with_ctx(|ctx| {
        declare(ctx, symbols);
        let e = parse(ctx, input);
        let x = parse(ctx, "x");
        let options = LimitOptions {
            to: Some(parse(ctx, to)),
            side,
        };
        let result = ctx.force(ctx.limit(e, x, options)?)?;
        Ok(text(ctx, result))
    })
}

/// The two-sided limit along a complex `x`.
pub fn limit(input: &str, to: &str) -> String {
    limit_declared(&[], input, to, LimitSide::Both)
}

/// The limit along a real `x`.
pub fn real_limit(input: &str, to: &str, side: LimitSide) -> String {
    limit_declared(&[("x", "Reals")], input, to, side)
}
