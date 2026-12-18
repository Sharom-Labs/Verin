//! The `root_counts` checker confirms results and refutes wrong ones.

use crate::engine::*;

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
#[ignore = "slow: about 1 ms of certificate checking (budget is 1 ms)"]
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
#[ignore = "slow: about 1 ms of certificate checking (budget is 1 ms)"]
fn radical_results_are_checked() {
    with_ctx(|ctx| {
        let p = parse(ctx, "(x^2 - 2)*(x^2 + 1)");
        let x = parse(ctx, "x");
        // Roots ±√2 and ±ⅈ.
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

#[test]
#[ignore = "slow: replay algebraic operations without a recording"]
fn algebraic_claims_need_the_right_factor_and_conjugate() {
    with_ctx(|ctx| {
        let e = parse(ctx, "sqrt(2)+sqrt(3)");
        let x = parse(ctx, "x");
        let mp = ctx.minimal_polynomial(e, x, MinimalPolynomialOptions::default())?;
        let r = ctx.to_root(e, ToRootOptions::default())?;
        for (name, inputs, right, wrong) in [
            (
                "minimal_polynomial",
                vec![Value::Expr(e), Value::Expr(x)],
                mp,
                parse(ctx, "x^5-10*x^3+x"),
            ),
            (
                "to_root",
                vec![Value::Expr(e)],
                r,
                parse(ctx, "sqrt(2)-sqrt(3)"),
            ),
        ] {
            assert_eq!(
                check(ctx, name, &inputs, &Value::Expr(right))?,
                if name == "to_root" {
                    EvidenceLevel::CedarProved
                } else {
                    EvidenceLevel::Inconclusive
                }
            );
            assert!(matches!(
                check(ctx, name, &inputs, &Value::Expr(wrong)),
                Err(Error {
                    kind: ErrorKind::ClaimRefuted { .. },
                    ..
                })
            ));
        }
        Ok(())
    });
}
