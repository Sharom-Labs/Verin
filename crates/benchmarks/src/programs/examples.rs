//! The polynomial pairs of SymPy's `benchmarks/polys.py`, built as the
//! original builds them (unexpanded products of powers), in setup.

use cedar::*;

use super::{integer, symbol};

pub(crate) fn sum(ctx: &Ctx<'_>, terms: &[Expr]) -> Result<Expr, Error> {
    ctx.construct_builtin(BuiltinFunction::Add, terms)
}

pub(crate) fn product(ctx: &Ctx<'_>, factors: &[Expr]) -> Result<Expr, Error> {
    ctx.construct_builtin(BuiltinFunction::Multiply, factors)
}

pub(crate) fn power(ctx: &Ctx<'_>, base: Expr, exponent: i64) -> Result<Expr, Error> {
    ctx.power(base, integer(ctx, exponent)?)
}

/// `x, y1, ..., yn`.
pub(crate) fn generators(ctx: &Ctx<'_>, n: usize) -> Result<(Expr, Vec<Expr>), Error> {
    let x = symbol(ctx, "x")?;
    let y = (1..=n)
        .map(|index| symbol(ctx, &format!("y{index}")))
        .collect::<Result<_, _>>()?;
    Ok((x, y))
}

/// The two polynomials `f` and `g` of an example (`d`, their gcd, is not
/// needed).
pub(crate) type Example = (Expr, Expr);

/// `d = (1 + x + Σy)**2`, `f = d*(-2 + x - Σy)**2`, `g = d*(2 + x + Σy)**2`.
pub(crate) fn linear_dense_quadratic(ctx: &Ctx<'_>, n: usize) -> Result<Example, Error> {
    let (x, y) = generators(ctx, n)?;
    let y_sum = sum(ctx, &y)?;
    let d = power(ctx, sum(ctx, &[integer(ctx, 1)?, x, y_sum])?, 2)?;
    let minus_y = ctx.multiply(integer(ctx, -1)?, y_sum)?;
    let f = ctx.multiply(
        d,
        power(ctx, sum(ctx, &[integer(ctx, -2)?, x, minus_y])?, 2)?,
    )?;
    let g = ctx.multiply(d, power(ctx, sum(ctx, &[integer(ctx, 2)?, x, y_sum])?, 2)?)?;
    Ok((f, g))
}

/// `d = 1 + x**(n+1) + Σ yi**(n+1)`, `f = d*(-2 + ...)`, `g = d*(2 + ...)`.
pub(crate) fn sparse_high_degree(ctx: &Ctx<'_>, n: usize) -> Result<Example, Error> {
    let (x, y) = generators(ctx, n)?;
    let degree = n as i64 + 1;
    let mut powers = vec![power(ctx, x, degree)?];
    for &yi in &y {
        powers.push(power(ctx, yi, degree)?);
    }
    let power_sum = sum(ctx, &powers)?;
    let d = ctx.add(integer(ctx, 1)?, power_sum)?;
    let f = ctx.multiply(d, ctx.add(integer(ctx, -2)?, power_sum)?)?;
    let g = ctx.multiply(d, ctx.add(integer(ctx, 2)?, power_sum)?)?;
    Ok((f, g))
}

/// `d = 1 + x**2*y1**2 + Σ_{i≥2} yi**2`,
/// `f = d*(-1 + x**2 - y1**2 + Σ_{i≥2} yi**2)`,
/// `g = d*(2 + x*y1 + Σ_{i≥2} yi)**2`.
pub(crate) fn quadratic_non_monic(ctx: &Ctx<'_>, n: usize) -> Result<Example, Error> {
    let (x, y) = generators(ctx, n)?;
    let rest_squares: Vec<Expr> = y[1..]
        .iter()
        .map(|&yi| power(ctx, yi, 2))
        .collect::<Result<_, _>>()?;
    let rest_squares = sum(ctx, &rest_squares)?;
    let x_squared = power(ctx, x, 2)?;
    let y1_squared = power(ctx, y[0], 2)?;
    let d = sum(
        ctx,
        &[
            integer(ctx, 1)?,
            ctx.multiply(x_squared, y1_squared)?,
            rest_squares,
        ],
    )?;
    let minus_y1_squared = ctx.multiply(integer(ctx, -1)?, y1_squared)?;
    let f = ctx.multiply(
        d,
        sum(
            ctx,
            &[integer(ctx, -1)?, x_squared, minus_y1_squared, rest_squares],
        )?,
    )?;
    let rest = sum(ctx, &y[1..])?;
    let g = ctx.multiply(
        d,
        power(
            ctx,
            sum(ctx, &[integer(ctx, 2)?, ctx.multiply(x, y[0])?, rest])?,
            2,
        )?,
    )?;
    Ok((f, g))
}

/// `d = -1 + x*Πy`, `f = d*(3 + x*Πy)`, `g = d*(-3 + x*Πy)`.
pub(crate) fn sparse_non_monic_quadratic(ctx: &Ctx<'_>, n: usize) -> Result<Example, Error> {
    let (x, y) = generators(ctx, n)?;
    let mut factors = vec![x];
    factors.extend(&y);
    let monomial = product(ctx, &factors)?;
    let d = ctx.add(integer(ctx, -1)?, monomial)?;
    let f = ctx.multiply(d, ctx.add(integer(ctx, 3)?, monomial)?)?;
    let g = ctx.multiply(d, ctx.add(integer(ctx, -3)?, monomial)?)?;
    Ok((f, g))
}

/// `d = (-x + I*y1)*n`, `f = (-I*x**n - 2*y1*y3 - I*(-y2 + n) - I*(y4 + y5))*d`,
/// `g = (-I*x**(n+1) - 2*y1*(y3 + n) - I*(-y2 + n + 1) - I*(y4 + y5))*d`,
/// over the Gaussian integers.
pub(crate) fn gaussian_integer(ctx: &Ctx<'_>, n: usize) -> Result<Example, Error> {
    let parse = |text: String| ctx.parse(&text, ParseOptions::default());
    let d = format!("((-x + I*y1)*{n})");
    let f = parse(format!(
        "(-I*x**{n} - 2*y1*y3 - I*(-y2 + {n}) - I*(y4 + y5))*{d}"
    ))?;
    let g = parse(format!(
        "(-I*x**{next} - 2*y1*(y3 + {n}) - I*(-y2 + {next}) - I*(y4 + y5))*{d}",
        next = n + 1
    ))?;
    Ok((f, g))
}
