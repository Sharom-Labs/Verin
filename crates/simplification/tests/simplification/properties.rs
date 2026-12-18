//! The promises: never larger, idempotent, equal at points.
use crate::support::*;
use verin::*;

const INPUTS: &[&str] = &[
    "sin(x)^2 + cos(x)^2",
    "2*sin(x)*cos(x) + exp(x)*exp(-x)",
    "(x^2 - 1)/(x - 1) + log(x) + log(y)",
    "a*x + b*x + sin(y)^4 + 2*sin(y)^2*cos(y)^2 + cos(y)^4",
    "exp(3*log(x) + y)",
    "x/x + (x^3 - x)/(x^2 + x)",
];

#[test]
#[ignore = "slow: property sweep over simplification fixed points and sizes"]
fn never_larger_and_idempotent() {
    with_ctx(|ctx| {
        for input in INPUTS {
            let e = parse(ctx, input);
            let once = ctx.simplify(e, SimplifyOptions::default())?;
            let twice = ctx.simplify(once, SimplifyOptions::default())?;
            assert_eq!(text(ctx, once), text(ctx, twice), "{input}");
            assert!(
                verin_simplification::size(ctx, once)? <= verin_simplification::size(ctx, e)?,
                "{input}"
            );
        }
        Ok(())
    })
}

#[test]
#[ignore = "slow: property sweep with independent certificate checks"]
fn every_result_checks() {
    with_ctx(|ctx| {
        let operation = ctx.operation("simplify").unwrap();
        let checker = ctx.registry().checkers(operation)[0];
        for input in INPUTS {
            let e = parse(ctx, input);
            let result = ctx.simplify(e, SimplifyOptions::default())?;
            let level = checker(ctx, &[Value::Expr(e)], &Value::Expr(result))?;
            assert!(
                level <= EvidenceLevel::NumericallyChecked,
                "{input}: {level:?}"
            );
        }
        Ok(())
    })
}
