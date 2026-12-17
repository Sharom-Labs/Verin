//! Derivatives of `abs`, `sign`, `conjugate`, `real_part`,
//! `imaginary_part`, and `phase`, confirmed by the `taylor_at_points`
//! checker along real variables.

use crate::engine::*;

use crate::support::*;

/// Declares `t` and `s` real, so parsing reuses them.
fn real_symbols(ctx: &Ctx<'_>) {
    let reals = parse(ctx, "Reals");
    for name in ["t", "s"] {
        let options = SymbolOptions {
            domain: Some(reals),
            ..SymbolOptions::default()
        };
        ctx.symbol(name, options).unwrap();
    }
}

fn check(ctx: &Ctx<'_>, input: &str, variable: &str) -> Result<EvidenceLevel, Error> {
    let e = parse(ctx, input);
    let result = derivative_of(ctx, e, variable, 1)?;
    check_claim(ctx, e, variable, result)
}

fn check_claim(
    ctx: &Ctx<'_>,
    e: Expr,
    variable: &str,
    result: Expr,
) -> Result<EvidenceLevel, Error> {
    let checkers = ctx
        .registry()
        .checkers(ctx.operation("derivative").unwrap());
    let inputs = [
        Value::Expr(e),
        Value::Expr(parse(ctx, variable)),
        Value::Integer(Integer::from_i64(1)),
    ];
    checkers[0](ctx, &inputs, &Value::Expr(result))
}

#[test]
fn magnitude_of_a_real_argument() {
    with_ctx(|ctx| {
        real_symbols(ctx);
        let e = parse(ctx, "|t - s|");
        // |t - s| is |s - t| (the canonical sign), so the derivative is -sign(s - t).
        assert_eq!(text(ctx, derivative_of(ctx, e, "t", 1)?), "-sign(s - t)");
        let e = parse(ctx, "|t·sin(t)|");
        assert_eq!(
            text(ctx, derivative_of(ctx, e, "t", 1)?),
            "|t|·cos(t)·sign(sin(t)) + |sin(t)|·sign(t)"
        );
        Ok(())
    })
}

#[test]
fn sign_of_a_real_argument_is_locally_constant() {
    with_ctx(|ctx| {
        real_symbols(ctx);
        let e = parse(ctx, "sign(t + 1/s)·t");
        assert_eq!(text(ctx, derivative_of(ctx, e, "t", 1)?), "sign(t + 1/s)");
        Ok(())
    })
}

#[test]
fn complex_arguments_need_a_real_variable() {
    with_ctx(|ctx| {
        real_symbols(ctx);
        let e = parse(ctx, "|x|");
        let error = derivative_of(ctx, e, "x", 1).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        for input in ["conjugate(x)", "real_part(x)", "phase(x)", "sign(x)"] {
            let e = parse(ctx, input);
            assert!(derivative_of(ctx, e, "x", 1).is_err(), "{input}");
        }
        // Along a real variable they are differentiable.
        let e = parse(ctx, "real_part(t·z)");
        assert_eq!(text(ctx, derivative_of(ctx, e, "t", 1)?), "real_part(z)");
        Ok(())
    })
}

#[test]
#[ignore = "slow: checks with boxes at several points"]
fn derivatives_check_along_real_variables() {
    with_ctx(|ctx| {
        real_symbols(ctx);
        for input in [
            "|t² - s|",
            "|t + z|",
            "sign(t + z)",
            "conjugate(t·z + t²)",
            "real_part(exp(t·z))",
            "imaginary_part(z·t³)",
            "phase(t + z)",
            "|t|·exp(t)",
        ] {
            let level = check(ctx, input, "t")?;
            assert_eq!(level, EvidenceLevel::NumericallyChecked, "{input}");
        }
        Ok(())
    })
}

#[test]
#[ignore = "slow: refutations search the sample points with boxes"]
fn wrong_rules_are_refuted() {
    with_ctx(|ctx| {
        real_symbols(ctx);
        let e = parse(ctx, "|t + z|");
        let wrong = parse(ctx, "sign(t + z)");
        assert!(matches!(
            check_claim(ctx, e, "t", wrong),
            Err(Error {
                kind: ErrorKind::ClaimRefuted { .. },
                ..
            })
        ));
        let e = parse(ctx, "|t|");
        let wrong = parse(ctx, "1");
        assert!(check_claim(ctx, e, "t", wrong).is_err());
        Ok(())
    })
}
