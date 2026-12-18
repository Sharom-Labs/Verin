//! SymPy's benchmark suite, `benchmarks/core/diff.py`: the Griewank and
//! Walther examples. The expressions are built in setup (the originals
//! build them in `setup`); the measured region is the differentiation and
//! the assembly of the result matrix.

use verin::*;

use super::text;
use crate::session::Session;

fn parse(ctx: &Ctx<'_>, source: &str) -> Result<Expr, Error> {
    ctx.parse(source, ParseOptions::default())
}

/// `y.diff(Matrix([x1, x2]))`: the column of `∂y/∂x1`, `∂y/∂x2`.
pub fn griewank_baby(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let y = parse(
        ctx,
        "(sin(x1/x2) + (x1/x2) - exp(x2)) * ((x1/x2) - exp(x2))",
    )?;
    let variables = [parse(ctx, "x1")?, parse(ctx, "x2")?];
    let result = session.measure(|| -> Result<Expr, Error> {
        let mut rows = Vec::with_capacity(variables.len());
        for &variable in &variables {
            let derivative = ctx.derivative(y, variable, DerivativeOptions::default())?;
            rows.push(vec![derivative]);
        }
        ctx.matrix(&rows, MatrixOptions::default())
    })?;
    text(ctx, result)
}

/// `y.jacobian(Matrix([nu, gamma, omega, t]))` for the lighthouse example.
pub fn griewank_lighthouse(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let rows = [
        vec![parse(
            ctx,
            "nu * tan(omega * t) / (gamma - tan(omega * t))",
        )?],
        vec![parse(
            ctx,
            "nu * gamma * tan(omega * t) / (gamma - tan(omega * t))",
        )?],
    ];
    let y = ctx.matrix(&rows, MatrixOptions::default())?;
    let mut variables = Vec::new();
    for name in ["nu", "gamma", "omega", "t"] {
        variables.push(parse(ctx, name)?);
    }
    let result = session.measure(|| ctx.jacobian(y, &variables, JacobianOptions::default()))?;
    text(ctx, result)
}

/// `benchmarks/core/diff.py`.
pub(crate) fn programs() -> Vec<(String, crate::session::Program)> {
    const DIFF: &str = "sympy-bench:benchmarks.core.diff:";
    vec![
        (
            format!("{DIFF}GriewankBabyExampleDerivatives.time_jacobian[0]"),
            griewank_baby as crate::session::Program,
        ),
        (
            format!("{DIFF}GriewankLighthouseExampleDerivatives.time_jacobian[0]"),
            griewank_lighthouse as crate::session::Program,
        ),
        (
            "sympy-bench:slow_benchmarks.core.diff:Gait2DDerivatives.time_jacobian[0]".to_string(),
            super::gait::gait_jacobian as crate::session::Program,
        ),
        (
            "sympy-bench:benchmarks.large_exprs:TimeLargeExpressionOperations.time_jacobian_wrt_symbols[0]".to_string(),
            super::large_expressions::jacobian_with_respect_to_symbols as crate::session::Program,
        ),
    ]
}
