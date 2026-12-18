//! Adapted from SymPy 1.14.0 `polys/tests/test_ring_series.py::test_rs_series`
//! (BSD-3-Clause): the truncated series of its expressions in `a` around 0.
//! SymPy's precision `n` is exclusive and Verin's `up_to` inclusive, so
//! `n = 5` is `up_to = 4`; on the grid of fifteenths of the Puiseux items,
//! `n = 2` is `up_to = 29/15`. Inputs are built in setup; the measured
//! region is `series_expansion` (and `without_big_o` for the whole test,
//! which compares polynomials as `rs_series(...).as_expr()` does).

use verin::*;

use super::{symbol, text};
use crate::session::Session;

fn parse(ctx: &Ctx<'_>, source: &str) -> Result<Expr, Error> {
    ctx.parse(source, ParseOptions::default())
}

fn options(ctx: &Ctx<'_>, up_to: &str) -> Result<SeriesExpansionOptions, Error> {
    Ok(SeriesExpansionOptions {
        at: None,
        up_to: Some(parse(ctx, up_to)?),
        side: SeriesExpansionSide::Both,
        ..Default::default()
    })
}

/// The expansions of `test_rs_series`: input and inclusive `up_to`.
const EXPANSIONS: [(&str, &str); 15] = [
    ("a", "4"),
    ("sin(a)", "4"),
    ("sin(a) + cos(a)", "4"),
    ("sin(a)*cos(a)", "4"),
    ("(sin(a) - a)*(cos(a^2) + a^4/2)", "9"),
    ("sin(a^2/2 + a/3) + cos(a/5)*sin(a/2)^3", "4"),
    ("sin(x^2 + a)*(cos(x^3 - 1) - a - a^2)", "4"),
    ("sin(a^2 - a/3 + 2)^5*exp(a^3 - a/2)", "9"),
    ("sin(a + b + c)", "4"),
    ("tan(sin(a^2 + 4) + b + c)", "5"),
    ("tan(a^(2/5) + a^(2/3) + a)", "29/15"),
    ("exp(a^(2/5) + a^(2/3) + a)", "14/15"),
    ("sin(a^(2/5) + a^(2/3) + a)", "29/15"),
    ("cos(a^(2/5) + a^(2/3) + a)", "29/15"),
    ("sin(a)/7", "4"),
];

/// The Puiseux expansions the SymPy test states explicitly (items 11 to 14).
const STATED: [(usize, &str); 4] = [
    (
        10,
        "a^(9/5) + a^(26/15) + a^(22/15) + a^(6/5)/3 + a + a^(2/3) + a^(2/5)",
    ),
    (11, "a^(4/5)/2 + a^(2/3) + a^(2/5) + 1"),
    (
        12,
        "-a^(9/5)/2 - a^(26/15)/2 - a^(22/15)/2 - a^(6/5)/6 + a + a^(2/3) + a^(2/5)",
    ),
    (
        13,
        "a^(28/15)/6 - a^(5/3) + a^(8/5)/24 - a^(7/5) - a^(4/3)/2 - a^(16/15) - a^(4/5)/2 + 1",
    ),
];

/// Every expansion of the test, then each truncated to its polynomial.
pub fn ring_series_test(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let a = symbol(ctx, "a")?;
    let mut inputs = Vec::with_capacity(EXPANSIONS.len());
    for (input, up_to) in EXPANSIONS {
        inputs.push((parse(ctx, input)?, options(ctx, up_to)?));
    }
    let results = session.measure(|| {
        inputs
            .iter()
            .map(|(input, options)| {
                let series = ctx.series_expansion(*input, a, options.clone())?;
                ctx.without_big_o(series, WithoutBigOOptions::default())
            })
            .collect::<Result<Vec<_>, Error>>()
    })?;
    for (index, &result) in results.iter().enumerate() {
        check_stated(ctx, index, result)?;
    }
    let texts = results
        .into_iter()
        .map(|result| text(ctx, result))
        .collect::<Result<Vec<_>, Error>>()?;
    Ok(texts.join("; "))
}

/// Checks the known terms `terms` of expansion `index` against the
/// expansion the SymPy test states, when it states one.
fn check_stated(ctx: &Ctx<'_>, index: usize, terms: Expr) -> Result<(), Error> {
    let Some((_, stated)) = STATED.iter().find(|(i, _)| *i == index) else {
        return Ok(());
    };
    let negated = ctx.multiply(ctx.integer(Integer::from_i64(-1))?, parse(ctx, stated)?)?;
    let difference = ctx.force(ctx.expand(ctx.add(terms, negated)?, ExpandOptions::default())?)?;
    if difference != ctx.integer(Integer::ZERO)? {
        return Err(Error::new(
            ErrorKind::Internal,
            format!(
                "series of {} is not the stated {stated}: {}",
                EXPANSIONS[index].0,
                text(ctx, terms)?
            ),
        ));
    }
    Ok(())
}

fn one(session: &Session<'_, '_>, index: usize) -> Result<String, Error> {
    let ctx = session.ctx();
    let a = symbol(ctx, "a")?;
    let (input, up_to) = EXPANSIONS[index];
    let input = parse(ctx, input)?;
    let options = options(ctx, up_to)?;
    let result = session.measure(|| ctx.series_expansion(input, a, options))?;
    check_stated(
        ctx,
        index,
        ctx.without_big_o(result, WithoutBigOOptions::default())?,
    )?;
    text(ctx, result)
}

/// The ids of the workloads, by program.
pub(crate) fn programs() -> Vec<(String, crate::session::Program)> {
    const TEST: &str = "sympy-test:polys/tests/test_ring_series.py::test_rs_series";
    let list: [(&str, crate::session::Program); 10] = [
        ("", ring_series_test),
        ("[sin(a)*cos(a)]", sine_times_cosine),
        (
            "[(sin(a) - a)*(cos(a**2) + a**4/2)]",
            sine_minus_identity_times_cosine,
        ),
        (
            "[sin(a**2/2 + a/3) + cos(a/5)*sin(a/2)**3]",
            sine_plus_cubed_sine,
        ),
        (
            "[sin(x**2 + a)*(cos(x**3 - 1) - a - a**2)]",
            sine_with_parameter,
        ),
        (
            "[sin(a**2 - a/3 + 2)**5*exp(a**3 - a/2)]",
            fifth_power_of_sine_times_exponential,
        ),
        ("[sin(a + b + c)]", sine_of_three_symbols),
        ("[tan(sin(a**2 + 4) + b + c)]", tangent_of_sine),
        ("[tan(a**(2/5) + a**(2/3) + a)]", tangent_of_puiseux_sum),
        ("[cos(a**(2/5) + a**(2/3) + a)]", cosine_of_puiseux_sum),
    ];
    list.into_iter()
        .map(|(suffix, program)| (format!("{TEST}{suffix}"), program))
        .collect()
}

pub fn sine_times_cosine(session: &Session<'_, '_>) -> Result<String, Error> {
    one(session, 3)
}

pub fn sine_minus_identity_times_cosine(session: &Session<'_, '_>) -> Result<String, Error> {
    one(session, 4)
}

pub fn sine_plus_cubed_sine(session: &Session<'_, '_>) -> Result<String, Error> {
    one(session, 5)
}

pub fn sine_with_parameter(session: &Session<'_, '_>) -> Result<String, Error> {
    one(session, 6)
}

pub fn fifth_power_of_sine_times_exponential(session: &Session<'_, '_>) -> Result<String, Error> {
    one(session, 7)
}

pub fn sine_of_three_symbols(session: &Session<'_, '_>) -> Result<String, Error> {
    one(session, 8)
}

pub fn tangent_of_sine(session: &Session<'_, '_>) -> Result<String, Error> {
    one(session, 9)
}

pub fn tangent_of_puiseux_sum(session: &Session<'_, '_>) -> Result<String, Error> {
    one(session, 10)
}

pub fn cosine_of_puiseux_sum(session: &Session<'_, '_>) -> Result<String, Error> {
    one(session, 13)
}
