use std::sync::Arc;

use verin_summation::field::{Field, Fraction, FunctionField, ParameterField};
use verin_summation::polynomial::Polynomial;
use verin_summation::reading::{self, Constant, Constants, Reader};
use verin_summation::recurrence::Recurrence;

use crate::engine::*;

/// Runs `body` in a fresh workspace on the registry of these tests.
pub fn with_ctx<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    let _test = verin_test_support::start();
    let workspace = Workspace::new(crate::engine::registry());
    let run = Run::unlimited();
    workspace
        .run(Arc::new(Settings::default()), &run, body)
        .unwrap()
}

pub fn parse(ctx: &Ctx<'_>, text: &str) -> Expr {
    ctx.parse(text, ParseOptions::default()).unwrap()
}

/// Runs `body` with the rational functions of `n` over ℚ and the given
/// parameters, in alphabetical order, and a reader of expressions.
pub fn with_functions(
    parameters: &[&str],
    body: impl FnOnce(
        &FunctionField<'_, Constants<'_, '_>>,
        &dyn Fn(&str) -> Fraction<Constant>,
    ) -> Result<(), Error>,
) {
    with_ctx(|ctx| {
        let n = parse(ctx, "n");
        let mut expressions: Vec<Expr> = parameters.iter().map(|name| parse(ctx, name)).collect();
        expressions.sort_by(|a, b| ctx.compare(*a, *b));
        let k = ParameterField::new(ctx, expressions.len());
        let f = FunctionField::new(&k);
        let found = reading::Parameters { expressions };
        let reader = Reader::new(&f, n, &found);
        body(&f, &|text| reader.read(parse(ctx, text)).unwrap())
    });
}

/// `Σ aᵢ(n) y(n+i)` from the texts of its coefficients, `a₀` first.
pub fn recurrence(
    read: &dyn Fn(&str) -> Fraction<Constant>,
    coefficients: &[&str],
) -> Recurrence<Constant> {
    Recurrence::new(
        coefficients
            .iter()
            .map(|text| polynomial(read, text))
            .collect(),
    )
    .unwrap()
}

pub fn polynomial(read: &dyn Fn(&str) -> Fraction<Constant>, text: &str) -> Polynomial<Constant> {
    let value = read(text);
    assert_eq!(value.denominator.degree_or_zero(), 0, "{text}");
    value.numerator
}

/// The constant that `text` is, not zero.
pub fn constant(read: &dyn Fn(&str) -> Fraction<Constant>, text: &str) -> Constant {
    let value = read(text);
    assert_eq!(value.numerator.degree(), Some(0), "{text}");
    assert_eq!(value.denominator.degree(), Some(0), "{text}");
    value.numerator.coefficients()[0].clone()
}

pub fn integers(k: &Constants<'_, '_>, values: &[i64]) -> Vec<Constant> {
    values
        .iter()
        .map(|value| k.integer(*value).unwrap())
        .collect()
}
