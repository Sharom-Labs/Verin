use crate::engine::*;
use crate::support::*;

#[test]
fn outside_every_method_the_integral_is_unevaluated() {
    assert_eq!(integral("x + exp(x^2)"), "x²/2 + integral(exp(x²), x)");
}

#[test]
#[ignore = "slow: proofs over a tower of two functions"]
fn an_exponential_of_a_sine_is_unevaluated() {
    assert_eq!(integral("exp(sin(x))"), "integral(exp(sin(x)), x)");
    assert_eq!(
        integral("x + exp(sin(x))"),
        "x²/2 + integral(exp(sin(x)), x)"
    );
}

#[test]
fn an_unevaluated_integral_differentiates_back() {
    with_ctx(|ctx| {
        let e = parse(ctx, "exp(x**2)");
        let result = integrate_with(ctx, e, "x", "auto")?;
        let x = parse(ctx, "x");
        let back = ctx.force(ctx.derivative(result, x, DerivativeOptions::default())?)?;
        assert_eq!(back, e);
        assert!(!ctx.is_complete(result, IsCompleteOptions::default())?);
        Ok(())
    });
}

#[test]
fn guards_of_the_integrand_stay() {
    with_ctx(|ctx| {
        let e = parse(ctx, "y/y");
        assert_eq!(
            text(ctx, integrate_with(ctx, e, "x", "auto")?),
            "x  (y ≠ 0)"
        );
        Ok(())
    });
}

#[test]
fn a_misspelled_method_is_refused() {
    with_ctx(|ctx| {
        let e = parse(ctx, "x");
        let x = parse(ctx, "x");
        let error = ctx
            .call_named(
                "integrate",
                &[Value::Expr(e), Value::Expr(x), Value::Text("hermit".into())],
            )
            .unwrap_err();
        assert!(error.message.contains("power_rule"));
        Ok(())
    });
}
