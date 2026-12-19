//! SymPy's benchmark suite: `benchmarks/core/expand.py` (expand without
//! options) and `benchmarks/polys.py` (gcd of expressions). The `dense`
//! and `sparse` variants of a gcd measure SymPy's `Poly` and polynomial
//! ring representations; Verin has no polynomial type at the expression
//! level, so all three run the same gcd of expressions.

use verin::*;

use super::examples::{
    Example, gaussian_integer, linear_dense_quadratic, quadratic_non_monic, sparse_high_degree,
    sparse_non_monic_quadratic,
};
use super::{integer, symbol, text};
use crate::session::Session;

use super::examples::{power, product, sum};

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
    let result = session.measure(|| ctx.force(ctx.expand(p, ExpandOptions::default())?))?;
    text(ctx, result)
}

/// `((x + y)*z).expand()` and `((x + z)*(x + y)*(y + z)).expand()`, with the
/// operands built inside the measured call as the original's are.
pub fn expand_products(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let (x, y, z) = (symbol(ctx, "x")?, symbol(ctx, "y")?, symbol(ctx, "z")?);
    let (first, second) = session.measure(|| {
        let first =
            ctx.force(ctx.expand(ctx.multiply(ctx.add(x, y)?, z)?, ExpandOptions::default())?)?;
        let x_z = ctx.add(x, z)?;
        let x_y = ctx.add(x, y)?;
        let y_z = ctx.add(y, z)?;
        let three = ctx.multiply(ctx.multiply(x_z, x_y)?, y_z)?;
        let second = ctx.force(ctx.expand(three, ExpandOptions::default())?)?;
        Ok::<_, Error>((first, second))
    })?;
    Ok(format!("{}; {}", text(ctx, first)?, text(ctx, second)?))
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
    gcd_gaussian_integer_1: gaussian_integer(1);
    gcd_gaussian_integer_2: gaussian_integer(2);
    gcd_gaussian_integer_3: gaussian_integer(3);
}

fn factor(session: &Session<'_, '_>, source: &str) -> Result<String, Error> {
    let ctx = session.ctx();
    let input = ctx.parse(source, ParseOptions::default())?;
    let output = session.measure(|| ctx.factor(input, FactorOptions::default()))?;
    text(ctx, output)
}

fn factor_square_free_layers(session: &Session<'_, '_>) -> Result<String, Error> {
    factor(session, "(x^30 - 1)*(x + 2)^3")
}

fn factor_rational_function(session: &Session<'_, '_>) -> Result<String, Error> {
    factor(session, "(x^10 - 1)/(x^30 + 1)")
}

fn factor_multivariate_lifting(session: &Session<'_, '_>) -> Result<String, Error> {
    factor(session, "(x^3 + x*y + y^2 + 1)*(x^2 + x*y^2 + y^3 + 2)")
}

/// `benchmarks/core/expand.py`, by workload id (the gcd workloads of
/// `benchmarks/polys.py` are in `polys`).
pub(crate) fn programs() -> Vec<(String, crate::session::Program)> {
    const EXPAND: &str = "sympy-bench:benchmarks.core.expand:";
    let expand: [(&str, crate::session::Program); 2] = [
        (
            "TimeExpand.time_expand_nothing_todo[0]",
            expand_nothing_to_do,
        ),
        ("TimeExpand.time_expand_arit[0]", expand_products),
    ];
    let mut programs = super::prefixed(EXPAND, &expand);
    programs.extend(super::prefixed(
        "factor_",
        &[
            ("square_free_layers", factor_square_free_layers),
            ("rational_function", factor_rational_function),
            ("multivariate_lifting", factor_multivariate_lifting),
        ],
    ));
    programs
}
