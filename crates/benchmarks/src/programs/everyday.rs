//! Short workloads that measure parsing, predicate decisions and expansion
//! directly rather than doing them in setup for another operation.

use verin::*;

use super::text;
use crate::session::{Program, Session};

fn parse_rational_expression(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let source = "sin(2*x + y) + (3*x^2 - 2*x*y + y^2)/(1 + x^2)";
    let result = session.measure(|| ctx.parse(source, ParseOptions::default()))?;
    text(ctx, result)
}

fn affine_bound(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let reals = ctx.parse("Reals", ParseOptions::default())?;
    let x = ctx.symbol(
        "x",
        SymbolOptions {
            domain: Some(reals),
            ..Default::default()
        },
    )?;
    let two = ctx.integer(Integer::from_i64(2))?;
    let three = ctx.integer(Integer::from_i64(3))?;
    let five = ctx.integer(Integer::from_i64(5))?;
    let lower = ctx.construct_builtin(BuiltinFunction::Greater, &[x, two])?;
    let affine = ctx.add(ctx.multiply(two, x)?, three)?;
    let claim = ctx.construct_builtin(BuiltinFunction::Greater, &[affine, five])?;
    let restricted = ctx.assume(claim, lower, AssumeOptions::default())?;
    let (always, sometimes) = session.measure(|| {
        Ok::<_, Error>((
            ctx.always(restricted, AlwaysOptions::default())?,
            ctx.sometimes(restricted, SometimesOptions::default())?,
        ))
    })?;
    Ok(format!("{always:?} {sometimes:?}"))
}

fn expand_binomial(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let input = ctx.parse("(1+x)^12", ParseOptions::default())?;
    let result = session.measure(|| ctx.force(ctx.expand(input, ExpandOptions::default())?))?;
    let reference = ctx.parse(
        "1+12*x+66*x^2+220*x^3+495*x^4+792*x^5+924*x^6+792*x^7+495*x^8+220*x^9+66*x^10+12*x^11+x^12",
        ParseOptions::default(),
    )?;
    Ok((result == reference).to_string())
}

fn solve_quadratic(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let x = super::symbol(ctx, "x")?;
    let equation = ctx.parse("2*x^2 - x - 3 = 0", ParseOptions::default())?;
    let solution =
        session.measure(|| ctx.force(ctx.solve(equation, &[x], SolveOptions::default())?))?;
    text(ctx, solution)
}

pub(crate) fn programs() -> Vec<(String, Program)> {
    super::prefixed(
        "verin:everyday:",
        &[
            ("parse_rational_expression", parse_rational_expression),
            ("affine_bound", affine_bound),
            ("expand_binomial", expand_binomial),
            ("solve_quadratic", solve_quadratic),
        ],
    )
}
