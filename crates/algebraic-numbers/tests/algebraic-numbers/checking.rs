//! The `root_counts` checker confirms results and refutes wrong ones.

use cedar::*;

use crate::support::*;

fn check(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let checkers = ctx.registry().checkers(ctx.operation(operation).unwrap());
    assert_eq!(checkers.len(), 1);
    checkers[0](ctx, inputs, output)
}

#[test]
#[ignore = "slow: refines complex boxes to 64 bits by bisection (Newton refinement is the follow-up)"]
fn all_roots_results_are_numerically_checked() {
    with_ctx(|ctx| {
        let p = parse(ctx, "x^3 - x - 1");
        let x = parse(ctx, "x");
        let roots = ctx.all_roots(p, x, AllRootsOptions::default())?;
        let output = Value::List(roots.into_iter().map(Value::Expr).collect());
        let level = check(ctx, "all_roots", &[Value::Expr(p), Value::Expr(x)], &output)?;
        assert_eq!(level, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
#[ignore = "slow: refines complex boxes to 64 bits by bisection (Newton refinement is the follow-up)"]
fn radical_results_are_checked() {
    with_ctx(|ctx| {
        let p = parse(ctx, "x^4 - 10*x^2 + 1");
        let x = parse(ctx, "x");
        // Roots ±√2 ± √3.
        let roots = ctx.all_roots(p, x, AllRootsOptions::default())?;
        let output = Value::List(roots.into_iter().map(Value::Expr).collect());
        let level = check(ctx, "all_roots", &[Value::Expr(p), Value::Expr(x)], &output)?;
        assert_eq!(level, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
fn a_wrong_root_is_refuted() {
    with_ctx(|ctx| {
        let p = parse(ctx, "x^3 - x - 1");
        let x = parse(ctx, "x");
        let wrong = root_of(ctx, "x^3 - x + 1", 0)?;
        let inputs = [
            Value::Expr(p),
            Value::Expr(x),
            Value::Integer(Integer::ZERO),
        ];
        let result = check(ctx, "root_of", &inputs, &Value::Expr(wrong));
        assert!(matches!(
            result,
            Err(Error {
                kind: ErrorKind::ClaimRefuted { .. },
                ..
            })
        ));
        Ok(())
    });
}
