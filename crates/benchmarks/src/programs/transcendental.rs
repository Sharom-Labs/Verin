//! Indefinite integrals from the SymPy benchmark suite, and the four
//! integrals in SymPy 1.14.0 test_issue_9858 (BSD-3-Clause). Setup and
//! differentiation are deliberately outside the measured region.
use super::{symbol, text};
use crate::session::Session;
use cedar::*;

fn run(
    session: &Session<'_, '_>,
    inputs: &[String],
    method: IntegrateMethod,
) -> Result<String, Error> {
    let ctx = session.ctx();
    let x = symbol(ctx, "x")?;
    let fs = inputs
        .iter()
        .map(|s| ctx.parse(s, ParseOptions::default()))
        .collect::<Result<Vec<_>, _>>()?;
    let solutions = session.measure(|| {
        fs.iter()
            .map(|&f| ctx.force(ctx.integrate(f, x, IntegrateOptions { method })?))
            .collect::<Result<Vec<_>, Error>>()
    })?;
    let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
    for (&f, &v) in fs.iter().zip(&solutions) {
        if !ctx.is_complete(v, IsCompleteOptions::default())?
            || check(ctx, &[Value::Expr(f), Value::Expr(x)], &Value::Expr(v))?
                != EvidenceLevel::CedarProved
        {
            return Err(Error::new(
                ErrorKind::Internal,
                format!(
                    "no exact derivative proof for {}: {}",
                    text(ctx, f)?,
                    text(ctx, v)?
                ),
            ));
        }
    }
    Ok(format!("{} complete, exact derivative", solutions.len()))
}
fn sum(n: usize, term: impl Fn(usize) -> String) -> String {
    (0..n).map(term).collect::<Vec<_>>().join("+")
}
pub fn risch<const FAMILY: usize, const N: usize, const EXPLICIT: bool>(
    session: &Session<'_, '_>,
) -> Result<String, Error> {
    let input = match FAMILY {
        1 => format!("x^{N}*exp(x)"),
        2 => format!(
            "({})/(1+{})",
            sum(N - 1, |i| format!("{}*exp({}*x)", i + 1, i + 1)),
            sum(N - 1, |i| format!("exp({}*x)", i + 1))
        ),
        3 => format!("1+{}", sum(N - 1, |i| format!("log(x)^{}", i + 1))),
        _ => unreachable!(),
    };
    run(
        session,
        &[input],
        if EXPLICIT {
            IntegrateMethod::Risch
        } else {
            IntegrateMethod::Auto
        },
    )
}
fn chain(n: usize) -> String {
    sum(n, |i| format!("x*exp({}*x)", i + 1))
}
pub fn parts<const N: usize>(session: &Session<'_, '_>) -> Result<String, Error> {
    run(session, &[chain(N)], IntegrateMethod::Auto)
}
pub fn cyclic<const N: usize>(session: &Session<'_, '_>) -> Result<String, Error> {
    run(
        session,
        &[format!("x^{N}*cos(x)*exp(x/4)")],
        IntegrateMethod::Auto,
    )
}
pub fn powers<const I: usize>(session: &Session<'_, '_>) -> Result<String, Error> {
    let input = [
        "sin(x)^7*cos(x)^4",
        "tan(x)^7*sec(x)^4",
        "cot(x)^9*csc(x)^3",
        "sin(x)^5*cos(x)^6",
    ][I];
    run(session, &[input.into()], IntegrateMethod::Auto)
}
pub fn substitution<const I: usize>(session: &Session<'_, '_>) -> Result<String, Error> {
    let input = [
        "(cot(x)^2+1)^3*csc(x)^2*cot(x)^3",
        "(sec(x)^2+tan(x)*sec(x))^2/(sec(x)+tan(x))^2",
        "x^3*exp(-x^4)*(1+x^4)^2",
        "exp(cos(x^2))*sin(x^2)*x*(1+cos(x^2))",
    ][I];
    run(session, &[input.into()], IntegrateMethod::Auto)
}
pub fn nested(session: &Session<'_, '_>) -> Result<String, Error> {
    run(
        session,
        &[
            "exp(x)*cos(exp(x))".into(),
            "exp(2*x)*cos(exp(x))".into(),
            "exp(10*x)*sin(exp(x))".into(),
            chain(7),
        ],
        IntegrateMethod::Auto,
    )
}
