//! SymPy's benchmark suite, `benchmarks/core/arit.py`: construction of sums,
//! products, quotients, and powers.
//!
//! Each program mirrors what the Python binding does for the same Python
//! expression (`crates/python/src/expression.rs`): `-x` multiplies by -1,
//! `x / y` multiplies by `y**-1`, and a Python integer becomes an engine
//! integer inside the measured call, as the binding converts it there.

use verin::*;

use super::{integer, symbol, text};
use crate::session::Session;

fn x_and_y<'w>(ctx: &Ctx<'w>) -> Result<(Expr, Expr), Error> {
    Ok((symbol(ctx, "x")?, symbol(ctx, "y")?))
}

/// `-x`
pub fn negate(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let x = symbol(ctx, "x")?;
    let result = session.measure(|| ctx.multiply(integer(ctx, -1)?, x))?;
    text(ctx, result)
}

/// `x + 1`
pub fn add_symbol_one(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let x = symbol(ctx, "x")?;
    let result = session.measure(|| ctx.add(x, integer(ctx, 1)?))?;
    text(ctx, result)
}

/// `1 + x` (Python calls `x.__radd__(1)`)
pub fn add_one_symbol(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let x = symbol(ctx, "x")?;
    let result = session.measure(|| ctx.add(integer(ctx, 1)?, x))?;
    text(ctx, result)
}

/// `x + y`
pub fn add_two_symbols(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let (x, y) = x_and_y(ctx)?;
    let result = session.measure(|| ctx.add(x, y))?;
    text(ctx, result)
}

/// `Add(*[x, y, z])`
pub fn add_three_symbols(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let (x, y) = x_and_y(ctx)?;
    let z = symbol(ctx, "z")?;
    let result = session.measure(|| ctx.construct_builtin(BuiltinFunction::Add, &[x, y, z]))?;
    text(ctx, result)
}

/// `sum_a5000 + a5000[0]`, where `sum_a5000 = Add(*symbols("a0:5000"))` is
/// built in setup.
pub fn add_to_five_thousand_terms(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let terms: Vec<Expr> = (0..5000)
        .map(|index| symbol(ctx, &format!("a{index}")))
        .collect::<Result<_, _>>()?;
    let sum = ctx.construct_builtin(BuiltinFunction::Add, &terms)?;
    let result = session.measure(|| ctx.add(sum, terms[0]))?;
    text(ctx, result)
}

/// `x*y`
pub fn multiply_two_symbols(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let (x, y) = x_and_y(ctx)?;
    let result = session.measure(|| ctx.multiply(x, y))?;
    text(ctx, result)
}

/// `Mul(*[x, y, z])`
pub fn multiply_three_symbols(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let (x, y) = x_and_y(ctx)?;
    let z = symbol(ctx, "z")?;
    let result =
        session.measure(|| ctx.construct_builtin(BuiltinFunction::Multiply, &[x, y, z]))?;
    text(ctx, result)
}

/// `x/y`
pub fn divide_symbols(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let (x, y) = x_and_y(ctx)?;
    let result = session.measure(|| ctx.multiply(x, ctx.power(y, integer(ctx, -1)?)?))?;
    text(ctx, result)
}

/// `2/y` (Python calls `y.__rtruediv__(2)`)
pub fn divide_two_by_symbol(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let y = symbol(ctx, "y")?;
    let result = session.measure(|| {
        let two = integer(ctx, 2)?;
        ctx.multiply(two, ctx.power(y, integer(ctx, -1)?)?)
    })?;
    text(ctx, result)
}

/// `Pow(x, 2)`
pub fn power_two(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let x = symbol(ctx, "x")?;
    let result = session.measure(|| ctx.power(x, integer(ctx, 2)?))?;
    text(ctx, result)
}

/// `Pow(x, 100)`
pub fn power_hundred(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let x = symbol(ctx, "x")?;
    let result = session.measure(|| ctx.power(x, integer(ctx, 100)?))?;
    text(ctx, result)
}

/// `(x**2)*(y**2) != (y**2)*(x**2)` and `2**x*2**(2*x) == 2**(3*x)`
/// (`Time_assumption.time_ncpow` with commutative symbols: structural
/// comparisons of canonical forms, which Python's `==` and `!=` are).
pub fn power_products_compare(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let (x, y) = x_and_y(ctx)?;
    let (different, equal) = session.measure(|| {
        let two = integer(ctx, 2)?;
        let x_squared = ctx.power(x, two)?;
        let y_squared = ctx.power(y, integer(ctx, 2)?)?;
        let left = ctx.multiply(x_squared, y_squared)?;
        let right = ctx.multiply(
            ctx.power(y, integer(ctx, 2)?)?,
            ctx.power(x, integer(ctx, 2)?)?,
        )?;
        let different = left != right;
        let two_to_x = ctx.power(integer(ctx, 2)?, x)?;
        let two_x = ctx.multiply(integer(ctx, 2)?, x)?;
        let product = ctx.multiply(two_to_x, ctx.power(integer(ctx, 2)?, two_x)?)?;
        let three_x = ctx.multiply(integer(ctx, 3)?, x)?;
        let equal = product == ctx.power(integer(ctx, 2)?, three_x)?;
        Ok::<_, Error>((different, equal))
    })?;
    Ok(format!("{different} {equal}"))
}

/// `benchmarks/core/arit.py`, by workload id.
pub(crate) fn programs() -> Vec<(String, crate::session::Program)> {
    const ARIT: &str = "sympy-bench:benchmarks.core.arit:";
    let arithmetic: [(&str, crate::session::Program); 13] = [
        ("Time_Arit.time_neg[0]", negate),
        ("Time_Arit.time_Add_x1[0]", add_symbol_one),
        ("Time_Arit.time_Add_1x[0]", add_one_symbol),
        ("Time_Arit.time_Add_xy[0]", add_two_symbols),
        ("Time_Arit.time_Add_xyz[0]", add_three_symbols),
        (
            "Time_Arit.time_Add_thousands[0]",
            add_to_five_thousand_terms,
        ),
        ("Time_Arit.time_Mul_xy[0]", multiply_two_symbols),
        ("Time_Arit.time_Mul_xyz[0]", multiply_three_symbols),
        ("Time_Arit.time_Div_xy[0]", divide_symbols),
        ("Time_Arit.time_Div_2y[0]", divide_two_by_symbol),
        ("Time_Arit.time_pow2[0]", power_two),
        ("Time_Arit.time_pow100[0]", power_hundred),
        ("Time_assumption.time_ncpow[0]", power_products_compare),
    ];
    super::prefixed(ARIT, &arithmetic)
}
