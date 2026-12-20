//! `series_expansion` and the series value's questions.

mod branches;
mod functions;
mod properties;
mod round_trip;
mod values;

use crate::engine::*;

use crate::support::parse;

/// The expansion of `text` in `x` around `at` through `up_to`, printed.
pub fn series(
    ctx: &Ctx<'_>,
    text: &str,
    at: &str,
    up_to: &str,
    side: SeriesExpansionSide,
) -> Result<Expr, Error> {
    let e = parse(ctx, text);
    let x = parse(ctx, "x");
    let options = SeriesExpansionOptions {
        at: Some(parse(ctx, at)),
        up_to: Some(parse(ctx, up_to)),
        side,
        ..Default::default()
    };
    ctx.series_expansion(e, x, options)
}

/// The known terms of the expansion as text (to compare with expected
/// expressions by parsing both).
pub fn terms(ctx: &Ctx<'_>, text: &str, up_to: &str) -> Expr {
    let s = series(ctx, text, "0", up_to, SeriesExpansionSide::Both).unwrap();
    ctx.without_big_o(s, WithoutBigOOptions::default()).unwrap()
}

/// Whether the expansion's known terms equal `expected` (both parsed, so
/// the comparison is between canonical forms).
pub fn assert_terms(ctx: &Ctx<'_>, text: &str, up_to: &str, expected: &str) {
    assert_terms_with_residual(ctx, text, up_to, expected, "0");
}

fn assert_terms_with_residual(
    ctx: &Ctx<'_>,
    text: &str,
    up_to: &str,
    expected: &str,
    residual: &str,
) {
    let got = terms(ctx, text, up_to);
    let want = parse(ctx, expected);
    let difference = ctx
        .add(
            got,
            ctx.multiply(ctx.integer(Integer::from_i64(-1)).unwrap(), want)
                .unwrap(),
        )
        .unwrap();
    let difference = ctx.expand(difference, ExpandOptions::default()).unwrap();
    let difference = ctx.force(difference).unwrap();
    assert_eq!(
        crate::support::text(ctx, difference),
        residual,
        "series of {text}: got {}, expected {expected}",
        crate::support::text(ctx, got)
    );
}
