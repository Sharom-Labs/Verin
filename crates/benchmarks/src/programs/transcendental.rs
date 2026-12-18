//! Indefinite integrals from the SymPy benchmark suite, and the four
//! integrals in SymPy 1.14.0 test_issue_9858 (BSD-3-Clause). Setup and
//! differentiation are deliberately outside the measured region.
use super::{symbol, text};
use crate::session::Session;
use verin::*;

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
            .map(|&f| {
                ctx.force(ctx.integrate(
                    f,
                    x,
                    IntegrateOptions {
                        method,
                        ..Default::default()
                    },
                )?)
            })
            .collect::<Result<Vec<_>, Error>>()
    })?;
    let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
    for (&f, &v) in fs.iter().zip(&solutions) {
        if !ctx.is_complete(v, IsCompleteOptions::default())?
            || check(ctx, &[Value::Expr(f), Value::Expr(x)], &Value::Expr(v))?
                != EvidenceLevel::VerinProved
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

/// SymPy 1.14.0 test_issue_10847_slow (BSD-3-Clause): a rational function
/// whose denominator is `(x + 1)²(x² + 1)²`.
pub fn issue_10847(session: &Session<'_, '_>) -> Result<String, Error> {
    run(
        session,
        &[
            "(4*x^4 + 4*x^3 + 16*x^2 + 12*x + 8)/(x^6 + 2*x^5 + 3*x^4 + 4*x^3 + 3*x^2 + 2*x + 1)"
                .into(),
        ],
        IntegrateMethod::Auto,
    )
}

/// SymPy 1.14.0 test_heurisch_issue_26930, indefinite integration.
pub fn issue_26930(session: &Session<'_, '_>) -> Result<String, Error> {
    run(session, &["x^(4/3)*log(x)".into()], IntegrateMethod::Auto)
}

/// Every program, by workload id.
pub(crate) fn programs() -> Vec<(String, crate::session::Program)> {
    vec![
        ("sympy-test:integrals/tests/test_manual.py::test_issue_9858".into(), nested),
        ("sympy-test:integrals/tests/test_heurisch.py::test_heurisch_issue_26930".into(), issue_26930),
        ("sympy-test:integrals/tests/test_manual.py::test_issue_10847_slow".into(), issue_10847),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch01.time_doit[0]".into(), risch::<1, 1, false>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch01.time_doit[1]".into(), risch::<1, 10, false>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch01.time_doit[2]".into(), risch::<1, 100, false>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch01.time_doit_risch[0]".into(), risch::<1, 1, true>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch01.time_doit_risch[1]".into(), risch::<1, 10, true>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch01.time_doit_risch[2]".into(), risch::<1, 100, true>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch02.time_doit[1]".into(), risch::<2, 10, false>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch02.time_doit[2]".into(), risch::<2, 100, false>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch02.time_doit_risch[1]".into(), risch::<2, 10, true>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch02.time_doit_risch[2]".into(), risch::<2, 100, true>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch03.time_doit[1]".into(), risch::<3, 10, false>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch03.time_doit[2]".into(), risch::<3, 100, false>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch03.time_doit_risch[1]".into(), risch::<3, 10, true>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch03.time_doit_risch[2]".into(), risch::<3, 100, true>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateCyclicParts.time_manualintegrate[0]".into(), cyclic::<1>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateCyclicParts.time_manualintegrate[1]".into(), cyclic::<2>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateCyclicParts.time_manualintegrate[2]".into(), cyclic::<3>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateIBPChain.time_manualintegrate[0]".into(), parts::<8>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateIBPChain.time_manualintegrate[1]".into(), parts::<16>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateIBPChain.time_manualintegrate[2]".into(), parts::<24>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateSubstitutionSearch.time_manualintegrate[0]".into(), substitution::<0>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateSubstitutionSearch.time_manualintegrate[1]".into(), substitution::<1>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateSubstitutionSearch.time_manualintegrate[2]".into(), substitution::<2>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateSubstitutionSearch.time_manualintegrate[3]".into(), substitution::<3>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateTrigPower.time_manualintegrate[0]".into(), powers::<0>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateTrigPower.time_manualintegrate[1]".into(), powers::<1>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateTrigPower.time_manualintegrate[2]".into(), powers::<2>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateTrigPower.time_manualintegrate[3]".into(), powers::<3>),
    ]
}
