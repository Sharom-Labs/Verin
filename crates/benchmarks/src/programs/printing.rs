//! SymPy's benchmark suite, `benchmarks/printing.py`: one-line text
//! (`str`) and LaTeX of deep and wide expressions, and of `n × n` matrices.

use verin::*;

use super::{integer, symbol};
use crate::session::Session;

/// `log(log(...log(x)))`, `depth` times, built in setup.
fn nested_logarithm(ctx: &Ctx<'_>, depth: usize) -> Result<Expr, Error> {
    let log = ctx.function_value(BuiltinFunction::Log.id())?;
    let mut expression = symbol(ctx, "x")?;
    for _ in 0..depth {
        expression = ctx.apply(log, &[expression])?;
    }
    Ok(expression)
}

/// `atan2(atan2(...), atan2(...))`, `depth` times with both arguments the
/// previous expression (a DAG that prints as a tree of `2^depth` leaves),
/// built in setup. `arctan_xy` takes coordinates in x, y order.
fn nested_arctan_xy(ctx: &Ctx<'_>, depth: usize) -> Result<Expr, Error> {
    let arctan_xy = ctx.registry().function("arctan_xy").ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            "benchmark setup: arctan_xy is not registered",
        )
    })?;
    let mut expression = symbol(ctx, "x")?;
    for _ in 0..depth {
        expression = ctx.construct(arctan_xy, &[expression, expression])?;
    }
    Ok(expression)
}

/// `((x + y)**n).expand()`, built in setup term by term from the binomial
/// coefficients: the same canonical sum, without needing `expand`.
fn expanded_binomial(ctx: &Ctx<'_>, n: i64) -> Result<Expr, Error> {
    let x = symbol(ctx, "x")?;
    let y = symbol(ctx, "y")?;
    let mut coefficient = Integer::from_i64(1);
    let mut terms = Vec::with_capacity(n as usize + 1);
    for k in 0..=n {
        let x_power = ctx.power(x, integer(ctx, k)?)?;
        let y_power = ctx.power(y, integer(ctx, n - k)?)?;
        let factors = [ctx.integer(coefficient.clone())?, x_power, y_power];
        terms.push(ctx.construct_builtin(BuiltinFunction::Multiply, &factors)?);
        // C(n, k + 1) = C(n, k) * (n - k) / (k + 1), exact at every step.
        let product = coefficient
            .multiply(&Integer::from_i64(n - k), ctx.run())
            .map_err(setup_error)?;
        coefficient = product
            .divide_floor(&Integer::from_i64(k + 1), ctx.run())
            .map_err(setup_error)?
            .0;
    }
    ctx.construct_builtin(BuiltinFunction::Add, &terms)
}

/// `Matrix(n, n, lambda i, j: x**(i + j))`, built in setup.
fn power_grid(ctx: &Ctx<'_>, n: i64) -> Result<Expr, Error> {
    let x = symbol(ctx, "x")?;
    let mut rows = Vec::with_capacity(n as usize);
    for i in 0..n {
        let mut row = Vec::with_capacity(n as usize);
        for j in 0..n {
            row.push(ctx.power(x, integer(ctx, i + j)?)?);
        }
        rows.push(row);
    }
    ctx.matrix(&rows, MatrixOptions::default())
}

fn setup_error(error: impl std::fmt::Debug) -> Error {
    Error::new(ErrorKind::Internal, format!("benchmark setup: {error:?}"))
}

fn print(
    session: &Session<'_, '_>,
    expression: Expr,
    form: Option<ToTextForm>,
) -> Result<String, Error> {
    let ctx = session.ctx();
    session.measure(|| {
        ctx.to_text(
            expression,
            ToTextOptions {
                form,
                ..Default::default()
            },
        )
    })
}

macro_rules! printing_programs {
    ($($name:ident: $build:ident($size:expr), $form:expr;)*) => {
        $(
            pub fn $name(session: &Session<'_, '_>) -> Result<String, Error> {
                let expression = $build(session.ctx(), $size)?;
                print(session, expression, $form)
            }
        )*
    };
}

printing_programs! {
    nested_logarithm_text_10: nested_logarithm(10), None;
    nested_logarithm_text_50: nested_logarithm(50), None;
    nested_logarithm_text_100: nested_logarithm(100), None;
    nested_logarithm_latex_10: nested_logarithm(10), Some(ToTextForm::Latex);
    nested_logarithm_latex_50: nested_logarithm(50), Some(ToTextForm::Latex);
    nested_logarithm_latex_100: nested_logarithm(100), Some(ToTextForm::Latex);
    nested_arctan2_text_2: nested_arctan_xy(2), None;
    nested_arctan2_text_5: nested_arctan_xy(5), None;
    nested_arctan2_text_10: nested_arctan_xy(10), None;
    nested_arctan2_latex_2: nested_arctan_xy(2), Some(ToTextForm::Latex);
    nested_arctan2_latex_5: nested_arctan_xy(5), Some(ToTextForm::Latex);
    nested_arctan2_latex_10: nested_arctan_xy(10), Some(ToTextForm::Latex);
    binomial_text_10: expanded_binomial(10), None;
    binomial_text_50: expanded_binomial(50), None;
    binomial_text_500: expanded_binomial(500), None;
    binomial_latex_10: expanded_binomial(10), Some(ToTextForm::Latex);
    binomial_latex_50: expanded_binomial(50), Some(ToTextForm::Latex);
    binomial_latex_500: expanded_binomial(500), Some(ToTextForm::Latex);
    matrix_text_10: power_grid(10), None;
    matrix_text_20: power_grid(20), None;
    matrix_text_30: power_grid(30), None;
    matrix_latex_10: power_grid(10), Some(ToTextForm::Latex);
    matrix_latex_20: power_grid(20), Some(ToTextForm::Latex);
    matrix_latex_30: power_grid(30), Some(ToTextForm::Latex);
}

/// `benchmarks/printing.py`, by workload id.
pub(crate) fn programs() -> Vec<(String, crate::session::Program)> {
    const PRINTING: &str = "sympy-bench:benchmarks.printing:";
    let printing: [(&str, crate::session::Program); 24] = [
        (
            "TimeNestedLogPrinting.time_str[0]",
            nested_logarithm_text_10,
        ),
        (
            "TimeNestedLogPrinting.time_str[1]",
            nested_logarithm_text_50,
        ),
        (
            "TimeNestedLogPrinting.time_str[2]",
            nested_logarithm_text_100,
        ),
        (
            "TimeNestedLogPrinting.time_latex[0]",
            nested_logarithm_latex_10,
        ),
        (
            "TimeNestedLogPrinting.time_latex[1]",
            nested_logarithm_latex_50,
        ),
        (
            "TimeNestedLogPrinting.time_latex[2]",
            nested_logarithm_latex_100,
        ),
        ("TimeNestedAtan2Printing.time_str[0]", nested_arctan2_text_2),
        ("TimeNestedAtan2Printing.time_str[1]", nested_arctan2_text_5),
        (
            "TimeNestedAtan2Printing.time_str[2]",
            nested_arctan2_text_10,
        ),
        (
            "TimeNestedAtan2Printing.time_latex[0]",
            nested_arctan2_latex_2,
        ),
        (
            "TimeNestedAtan2Printing.time_latex[1]",
            nested_arctan2_latex_5,
        ),
        (
            "TimeNestedAtan2Printing.time_latex[2]",
            nested_arctan2_latex_10,
        ),
        ("TimePolyPrintin.time_str[0]", binomial_text_10),
        ("TimePolyPrintin.time_str[1]", binomial_text_50),
        ("TimePolyPrintin.time_str[2]", binomial_text_500),
        ("TimePolyPrintin.time_latex[0]", binomial_latex_10),
        ("TimePolyPrintin.time_latex[1]", binomial_latex_50),
        ("TimePolyPrintin.time_latex[2]", binomial_latex_500),
        ("TimeMatrixPrinting.time_str[0]", matrix_text_10),
        ("TimeMatrixPrinting.time_str[1]", matrix_text_20),
        ("TimeMatrixPrinting.time_str[2]", matrix_text_30),
        ("TimeMatrixPrinting.time_latex[0]", matrix_latex_10),
        ("TimeMatrixPrinting.time_latex[1]", matrix_latex_20),
        ("TimeMatrixPrinting.time_latex[2]", matrix_latex_30),
    ];
    super::prefixed(PRINTING, &printing)
}
