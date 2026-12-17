//! SymPy's benchmark suite: `benchmarks/core/expand.py` (expand without
//! options) and `benchmarks/polys.py` (gcd of expressions, the `expr`
//! variants; the `dense` and `sparse` variants use `Poly` and polynomial
//! rings, which Cedar does not expose).

use cedar::*;

use super::{integer, symbol, text};
use crate::session::Session;

fn sum(ctx: &Ctx<'_>, terms: &[Expr]) -> Result<Expr, Error> {
    ctx.construct_builtin(BuiltinFunction::Add, terms)
}

fn product(ctx: &Ctx<'_>, factors: &[Expr]) -> Result<Expr, Error> {
    ctx.construct_builtin(BuiltinFunction::Multiply, factors)
}

fn power(ctx: &Ctx<'_>, base: Expr, exponent: i64) -> Result<Expr, Error> {
    ctx.power(base, integer(ctx, exponent)?)
}

/// `p.expand()` with `p = 3*x**2*y*z**7 + 7*x*y*z**2 + 4*x + x*y**4`, built
/// at import time in the original (setup here).
pub fn expand_nothing_to_do(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let (x, y, z) = (symbol(ctx, "x")?, symbol(ctx, "y")?, symbol(ctx, "z")?);
    let p = sum(
        ctx,
        &[
            product(
                ctx,
                &[integer(ctx, 3)?, power(ctx, x, 2)?, y, power(ctx, z, 7)?],
            )?,
            product(ctx, &[integer(ctx, 7)?, x, y, power(ctx, z, 2)?])?,
            product(ctx, &[integer(ctx, 4)?, x])?,
            product(ctx, &[x, power(ctx, y, 4)?])?,
        ],
    )?;
    let result = session.measure(|| ctx.expand(p, ExpandOptions::default()))?;
    text(ctx, result)
}

/// `((x + y)*z).expand()` and `((x + z)*(x + y)*(y + z)).expand()`, with the
/// operands built inside the measured call as the original's are.
pub fn expand_products(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let (x, y, z) = (symbol(ctx, "x")?, symbol(ctx, "y")?, symbol(ctx, "z")?);
    let (first, second) = session.measure(|| {
        let first = ctx.expand(ctx.multiply(ctx.add(x, y)?, z)?, ExpandOptions::default())?;
        let x_z = ctx.add(x, z)?;
        let x_y = ctx.add(x, y)?;
        let y_z = ctx.add(y, z)?;
        let three = ctx.multiply(ctx.multiply(x_z, x_y)?, y_z)?;
        let second = ctx.expand(three, ExpandOptions::default())?;
        Ok::<_, Error>((first, second))
    })?;
    Ok(format!("{}; {}", text(ctx, first)?, text(ctx, second)?))
}

/// `x, y1, ..., yn`.
fn generators(ctx: &Ctx<'_>, n: usize) -> Result<(Expr, Vec<Expr>), Error> {
    let x = symbol(ctx, "x")?;
    let y = (1..=n)
        .map(|index| symbol(ctx, &format!("y{index}")))
        .collect::<Result<_, _>>()?;
    Ok((x, y))
}

/// The three polynomials of a gcd example, as the original builds them
/// (unexpanded products of powers).
type Example = (Expr, Expr);

/// `d = (1 + x + Σy)**2`, `f = d*(-2 + x - Σy)**2`, `g = d*(2 + x + Σy)**2`.
fn linear_dense_quadratic(ctx: &Ctx<'_>, n: usize) -> Result<Example, Error> {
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
fn sparse_high_degree(ctx: &Ctx<'_>, n: usize) -> Result<Example, Error> {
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
fn quadratic_non_monic(ctx: &Ctx<'_>, n: usize) -> Result<Example, Error> {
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
fn sparse_non_monic_quadratic(ctx: &Ctx<'_>, n: usize) -> Result<Example, Error> {
    let (x, y) = generators(ctx, n)?;
    let mut factors = vec![x];
    factors.extend(&y);
    let monomial = product(ctx, &factors)?;
    let d = ctx.add(integer(ctx, -1)?, monomial)?;
    let f = ctx.multiply(d, ctx.add(integer(ctx, 3)?, monomial)?)?;
    let g = ctx.multiply(d, ctx.add(integer(ctx, -3)?, monomial)?)?;
    Ok((f, g))
}

fn greatest_common_divisor(
    session: &Session<'_, '_>,
    build: fn(&Ctx<'_>, usize) -> Result<Example, Error>,
    n: usize,
) -> Result<String, Error> {
    let ctx = session.ctx();
    let (f, g) = build(ctx, n)?;
    let result = session.measure(|| ctx.gcd(f, g, GcdOptions::default()))?;
    text(ctx, result)
}

macro_rules! gcd_programs {
    ($($name:ident: $build:ident($n:expr);)*) => {
        $(
            pub fn $name(session: &Session<'_, '_>) -> Result<String, Error> {
                greatest_common_divisor(session, $build, $n)
            }
        )*
    };
}

gcd_programs! {
    gcd_linear_dense_1: linear_dense_quadratic(1);
    gcd_linear_dense_2: linear_dense_quadratic(2);
    gcd_linear_dense_3: linear_dense_quadratic(3);
    gcd_sparse_high_degree_1: sparse_high_degree(1);
    gcd_sparse_high_degree_3: sparse_high_degree(3);
    gcd_sparse_high_degree_5: sparse_high_degree(5);
    gcd_quadratic_non_monic_1: quadratic_non_monic(1);
    gcd_quadratic_non_monic_2: quadratic_non_monic(2);
    gcd_quadratic_non_monic_3: quadratic_non_monic(3);
    gcd_sparse_non_monic_1: sparse_non_monic_quadratic(1);
    gcd_sparse_non_monic_3: sparse_non_monic_quadratic(3);
    gcd_sparse_non_monic_5: sparse_non_monic_quadratic(5);
}
