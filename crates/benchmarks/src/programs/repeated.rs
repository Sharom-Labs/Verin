//! SymPy's benchmark suite: `benchmarks/cse.py`, common subexpression
//! elimination (`lift_repeated`). A list of expressions is lifted as one
//! `tuple`, which is never lifted itself; a SymPy `Matrix` is a Verin
//! `matrix`. Only the lifting is measured.

use verin::*;

use super::{integer, symbol, text};
use crate::session::{Program, Session};

const CSE: &str = "sympy-bench:benchmarks.cse:";

/// The programs of `benchmarks/cse.py` but the Kalman filter (which needs
/// matrix symbols).
pub(crate) fn programs() -> Vec<(String, Program)> {
    let list: [(&str, Program); 12] = [
        ("TimeCSE.time_cse[0]", alternating_2_8),
        ("TimeCSE.time_cse[1]", alternating_3_8),
        ("TimeCSE.time_cse[2]", alternating_4_8),
        ("TimeCSE.time_cse[3]", alternating_2_9),
        ("TimeCSE.time_cse[4]", alternating_2_10),
        ("TimeCSE.time_cse[5]", alternating_2_11),
        ("GriewankBabyExampleCSE.time_function_cse[0]", baby_example),
        ("GriewankBabyExampleCSE.time_jacobian_cse[0]", baby_jacobian),
        ("GriewankBabyExampleCSE.time_combined_cse[0]", baby_combined),
        (
            "GriewankLighthouseExampleCSE.time_function_cse[0]",
            lighthouse_example,
        ),
        (
            "GriewankLighthouseExampleCSE.time_jacobian_cse[0]",
            lighthouse_jacobian,
        ),
        (
            "GriewankLighthouseExampleCSE.time_combined_cse[0]",
            lighthouse_combined,
        ),
    ];
    list.iter()
        .map(|&(id, program)| (format!("{CSE}{id}"), program))
        .collect()
}

/// The result as text: `s = value; ...; expression`.
pub(crate) fn lifted_text(ctx: &Ctx<'_>, list: &[Expr]) -> Result<String, Error> {
    let Some((&expression, definitions)) = list.split_first() else {
        return Ok(String::new());
    };
    let mut parts = Vec::with_capacity(definitions.len() / 2 + 1);
    for pair in definitions.chunks(2) {
        if let [name, value] = pair {
            parts.push(format!("{} = {}", text(ctx, *name)?, text(ctx, *value)?));
        }
    }
    parts.push(text(ctx, expression)?);
    Ok(parts.join("; "))
}

fn lift(session: &Session<'_, '_>, e: Expr) -> Result<String, Error> {
    let ctx = session.ctx();
    let result = session.measure(|| ctx.lift_repeated(e, LiftRepeatedOptions::default()))?;
    lifted_text(ctx, &result)
}

/// `nexprs` sums `x0 - x1 + x2 - ...` of `nterms` terms with alternating
/// signs, the `i`-th starting with `(-1)^i` (the suite's
/// `_get_args_exprs`), in a tuple.
fn alternating(session: &Session<'_, '_>, count: usize, terms: usize) -> Result<String, Error> {
    let ctx = session.ctx();
    let symbols: Vec<Expr> = (0..terms)
        .map(|j| symbol(ctx, &format!("x{j}")))
        .collect::<Result<_, _>>()?;
    let mut sums = Vec::with_capacity(count);
    for i in 0..count {
        let mut sum = integer(ctx, 0)?;
        for (j, &x) in symbols.iter().enumerate() {
            let sign = integer(ctx, if (i + j) % 2 == 0 { 1 } else { -1 })?;
            sum = ctx.add(sum, ctx.multiply(x, sign)?)?;
        }
        sums.push(sum);
    }
    let all = ctx.construct_builtin(BuiltinFunction::Tuple, &sums)?;
    lift(session, all)
}

fn alternating_2_8(session: &Session<'_, '_>) -> Result<String, Error> {
    alternating(session, 2, 8)
}

fn alternating_3_8(session: &Session<'_, '_>) -> Result<String, Error> {
    alternating(session, 3, 8)
}

fn alternating_4_8(session: &Session<'_, '_>) -> Result<String, Error> {
    alternating(session, 4, 8)
}

fn alternating_2_9(session: &Session<'_, '_>) -> Result<String, Error> {
    alternating(session, 2, 9)
}

fn alternating_2_10(session: &Session<'_, '_>) -> Result<String, Error> {
    alternating(session, 2, 10)
}

fn alternating_2_11(session: &Session<'_, '_>) -> Result<String, Error> {
    alternating(session, 2, 11)
}

fn call(ctx: &Ctx<'_>, function: BuiltinFunction, argument: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(function, &[argument])
}

fn divide(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.multiply(a, ctx.power(b, integer(ctx, -1)?)?)
}

fn subtract(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.add(a, ctx.multiply(integer(ctx, -1)?, b)?)
}

/// Griewank and Walther's baby example and its variables:
/// `(sin(x1/x2) + x1/x2 - exp(x2)) * (x1/x2 - exp(x2))`.
fn baby(ctx: &Ctx<'_>) -> Result<(Expr, [Expr; 2]), Error> {
    let (x1, x2) = (symbol(ctx, "x1")?, symbol(ctx, "x2")?);
    let ratio = divide(ctx, x1, x2)?;
    let exp = call(ctx, BuiltinFunction::Exp, x2)?;
    let first = subtract(
        ctx,
        ctx.add(call(ctx, BuiltinFunction::Sin, ratio)?, ratio)?,
        exp,
    )?;
    let y = ctx.multiply(first, subtract(ctx, ratio, exp)?)?;
    Ok((y, [x1, x2]))
}

/// `G = y.diff(Matrix([x1, x2]))`, the column of derivatives (built in
/// setup, as the original does).
fn baby_derivatives(ctx: &Ctx<'_>, y: Expr, variables: &[Expr]) -> Result<Expr, Error> {
    let mut rows = Vec::with_capacity(variables.len());
    for &variable in variables {
        rows.push(vec![ctx.derivative(
            y,
            variable,
            DerivativeOptions::default(),
        )?]);
    }
    ctx.matrix(&rows, MatrixOptions::default())
}

fn baby_example(session: &Session<'_, '_>) -> Result<String, Error> {
    let (y, _) = baby(session.ctx())?;
    lift(session, y)
}

fn baby_jacobian(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let (y, variables) = baby(ctx)?;
    lift(session, baby_derivatives(ctx, y, &variables)?)
}

/// `cse([y, G])`.
fn baby_combined(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let (y, variables) = baby(ctx)?;
    let both = [y, baby_derivatives(ctx, y, &variables)?];
    lift(
        session,
        ctx.construct_builtin(BuiltinFunction::Tuple, &both)?,
    )
}

/// Griewank and Walther's lighthouse example and its variables: the column
/// `[nu tan(omega t) / (gamma - tan(omega t)),
///   nu gamma tan(omega t) / (gamma - tan(omega t))]`.
pub(super) fn lighthouse(ctx: &Ctx<'_>) -> Result<(Expr, [Expr; 4]), Error> {
    let [nu, gamma, omega, t] = ["nu", "gamma", "omega", "t"].map(|name| symbol(ctx, name));
    let (nu, gamma, omega, t) = (nu?, gamma?, omega?, t?);
    let tangent = || call(ctx, BuiltinFunction::Tan, ctx.multiply(omega, t)?);
    let first = divide(
        ctx,
        ctx.multiply(nu, tangent()?)?,
        subtract(ctx, gamma, tangent()?)?,
    )?;
    let second = divide(
        ctx,
        ctx.multiply(ctx.multiply(nu, gamma)?, tangent()?)?,
        subtract(ctx, gamma, tangent()?)?,
    )?;
    let y = ctx.matrix(&[vec![first], vec![second]], MatrixOptions::default())?;
    Ok((y, [nu, gamma, omega, t]))
}

fn lighthouse_example(session: &Session<'_, '_>) -> Result<String, Error> {
    let (y, _) = lighthouse(session.ctx())?;
    lift(session, y)
}

/// `G = y.jacobian(Matrix([nu, gamma, omega, t]))`, built in setup.
fn lighthouse_jacobian(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let (y, variables) = lighthouse(ctx)?;
    lift(
        session,
        ctx.jacobian(y, &variables, JacobianOptions::default())?,
    )
}

/// `cse([y, G])`.
fn lighthouse_combined(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let (y, variables) = lighthouse(ctx)?;
    let both = [y, ctx.jacobian(y, &variables, JacobianOptions::default())?];
    lift(
        session,
        ctx.construct_builtin(BuiltinFunction::Tuple, &both)?,
    )
}
