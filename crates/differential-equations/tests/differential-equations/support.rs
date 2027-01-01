use std::sync::Arc;

use verin_differential_equations::check::{self, Verdict};
use verin_differential_equations::field::{Field, Fraction, FunctionField, ParameterField};
use verin_differential_equations::operator::Operator;
use verin_differential_equations::problem::{
    Answer, Equation, Family, Kind, Method, Relation, Solver,
};
use verin_differential_equations::reading::{self, Constant, Constants, Reader};
use verin_differential_equations::{EngineServices, solve};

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

pub fn text(ctx: &Ctx<'_>, e: Expr) -> String {
    ctx.to_text(e, ToTextOptions::default()).unwrap()
}

fn declare_reals(ctx: &Ctx<'_>, names: &[&str]) {
    let reals = parse(ctx, "Reals");
    for name in names {
        let options = SymbolOptions {
            domain: Some(reals),
            ..SymbolOptions::default()
        };
        ctx.symbol(name, options).unwrap();
    }
}

/// `left = 0` in real `x`, `y`, `p = y'`, `q = y''`, and `r = y'''`, with
/// real `a`, `b`, and `c`.
pub fn equation(ctx: &Ctx<'_>, left: &str) -> Equation {
    declare_reals(ctx, &["x", "y", "p", "q", "r", "a", "b", "c"]);
    let jets: Vec<Expr> = ["y", "p", "q", "r"].map(|name| parse(ctx, name)).to_vec();
    Equation::new(ctx, parse(ctx, "x"), &jets, parse(ctx, left)).unwrap()
}

pub fn with_solver<R>(
    ctx: &Ctx<'_>,
    body: impl FnOnce(&Solver<'_, '_>) -> Result<R, Error>,
) -> Result<R, Error> {
    body(&Solver::new(ctx, &EngineServices, 0))
}

/// The answer, each family of which is checked once more.
pub fn answer(ctx: &Ctx<'_>, left: &str) -> Answer {
    let equation = equation(ctx, left);
    with_solver(ctx, |solver| {
        let answer = solve(solver, &equation)?;
        for family in &answer.families {
            assert!(
                matches!(check::verify(solver, &equation, family)?, Verdict::Holds(_)),
                "{left}: {family:?}"
            );
        }
        Ok(answer)
    })
    .unwrap()
}

/// Solves each equation and asserts that the method finds a general
/// family.
pub fn assert_general(cases: &[(&str, Method)]) {
    for &(left, method) in cases {
        with_ctx(|ctx| {
            let answer = answer(ctx, left);
            assert!(
                answer
                    .families
                    .iter()
                    .any(|family| family.kind == Kind::General && family.method == method),
                "{left}: {:?}",
                answer.attempts
            );
            Ok(())
        });
    }
}

/// An explicit family without constants, for the check.
pub fn explicit(ctx: &Ctx<'_>, value: &str) -> Family {
    Family::new(
        Relation::Explicit(parse(ctx, value)),
        &[],
        Kind::Particular,
        Method::Separable,
    )
}

/// Runs `body` with the field ℚ(x) and a reader of expressions in `x`.
pub fn with_rational_functions(
    body: impl FnOnce(
        &FunctionField<'_, Constants<'_, '_>>,
        &dyn Fn(&str) -> Fraction<Constant>,
    ) -> Result<(), Error>,
) {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let k = ParameterField::new(ctx, 0);
        let f = FunctionField::new(&k);
        let parameters = reading::Parameters::default();
        let reader = Reader::new(&f, x, &parameters)?;
        body(&f, &|text| reader.read(parse(ctx, text)).unwrap())
    });
}

/// `Σ cᵢ Dⁱ` from the texts of its coefficients, constant term first.
pub fn operator<K: Field<Element = Constant>>(
    f: &FunctionField<'_, K>,
    read: &dyn Fn(&str) -> Fraction<Constant>,
    coefficients: &[&str],
) -> Operator<Constant> {
    Operator::new(f, coefficients.iter().map(|text| read(text)).collect())
}
