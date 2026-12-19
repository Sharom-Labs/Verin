//! SymPy's benchmark suite: the polynomial and rational integrands of
//! `benchmarks/integrate.py` and `benchmarks/manualintegrate.py`. The
//! integrands are built in setup, as the originals build them in `setup`;
//! the measured region is `integrate`.

use verin::*;

use super::{symbol, text};
use crate::session::Session;

fn parse(ctx: &Ctx<'_>, source: &str) -> Result<Expr, Error> {
    ctx.parse(source, ParseOptions::default())
}

fn integrate_measured(session: &Session<'_, '_>, integrand: Expr) -> Result<String, Error> {
    let ctx = session.ctx();
    let x = symbol(ctx, "x")?;
    let result = session
        .measure(|| ctx.force(ctx.integrate(integrand, x, IntegrateOptions::default())?))?;
    text(ctx, result)
}

/// `Add(*[(k + 1)*x**k for k in range(degree)]) + (x + 3)**5*(2*x - 1)**4`.
fn polynomial(session: &Session<'_, '_>, degree: usize) -> Result<String, Error> {
    let mut source = String::new();
    for k in 0..degree {
        source.push_str(&format!("{}*x**{k} + ", k + 1));
    }
    source.push_str("(x + 3)**5*(2*x - 1)**4");
    let integrand = parse(session.ctx(), &source)?;
    integrate_measured(session, integrand)
}

pub fn polynomial_degree_10(session: &Session<'_, '_>) -> Result<String, Error> {
    polynomial(session, 10)
}

pub fn polynomial_degree_30(session: &Session<'_, '_>) -> Result<String, Error> {
    polynomial(session, 30)
}

pub fn polynomial_degree_60(session: &Session<'_, '_>) -> Result<String, Error> {
    polynomial(session, 60)
}

/// `log(Add(*[exp(i*x) for i in range(1)])).diff(x)`, which is 0.
pub fn risch_logarithm_of_one(session: &Session<'_, '_>) -> Result<String, Error> {
    let integrand = parse(session.ctx(), "0")?;
    integrate_measured(session, integrand)
}

/// `Add(*[log(x)**i for i in range(1)])`, which is 1.
pub fn risch_powers_of_logarithm_one(session: &Session<'_, '_>) -> Result<String, Error> {
    let integrand = parse(session.ctx(), "1")?;
    integrate_measured(session, integrand)
}

/// `1 / (a + b*x**2)` with complex `a`, `b`, `x`.
pub fn rational_quadratic(session: &Session<'_, '_>) -> Result<String, Error> {
    let integrand = parse(session.ctx(), "1/(a + b*x**2)")?;
    integrate_measured(session, integrand)
}

fn hermite_repeated_denominator(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let input = parse(ctx, "1/(x^2 + 1)^2")?;
    let x = symbol(ctx, "x")?;
    let options = IntegrateOptions {
        method: IntegrateMethod::Hermite,
        ..Default::default()
    };
    let output = session.measure(|| ctx.integrate(input, x, options))?;
    text(ctx, output)
}

/// `benchmarks/integrate.py` and `benchmarks/manualintegrate.py`.
pub(crate) fn programs() -> Vec<(String, crate::session::Program)> {
    const RISCH: &str = "sympy-bench:benchmarks.integrate:";
    const MANUAL: &str = "sympy-bench:benchmarks.manualintegrate:";
    let mut programs: Vec<(String, crate::session::Program)> = vec![
        (
            "verin:integrate:hermite-checkpoint".into(),
            hermite_repeated_denominator,
        ),
        (
            format!("{RISCH}TimeIntegrationRisch02.time_doit[0]"),
            risch_logarithm_of_one,
        ),
        (
            format!("{RISCH}TimeIntegrationRisch02.time_doit_risch[0]"),
            risch_logarithm_of_one,
        ),
        (
            format!("{RISCH}TimeIntegrationRisch03.time_doit[0]"),
            risch_powers_of_logarithm_one,
        ),
        (
            format!("{RISCH}TimeIntegrationRisch03.time_doit_risch[0]"),
            risch_powers_of_logarithm_one,
        ),
        (
            format!("{MANUAL}TimeManualIntegrateSymbolicQuadratic.time_rational_quadratic[0]"),
            rational_quadratic,
        ),
    ];
    let polynomials: [crate::session::Program; 3] = [
        polynomial_degree_10,
        polynomial_degree_30,
        polynomial_degree_60,
    ];
    for (index, program) in polynomials.into_iter().enumerate() {
        programs.push((
            format!("{MANUAL}TimeManualIntegratePolynomial.time_manualintegrate[{index}]"),
            program,
        ));
    }
    programs
}
