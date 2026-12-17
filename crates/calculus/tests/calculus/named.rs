//! Derivatives of the named elementary functions: the inverse
//! trigonometric functions, `arctan2`, and the hyperbolic functions and
//! their inverses.

use cedar::*;

use crate::support::*;

/// `name(arguments)`, by ordinary construction.
fn call(ctx: &Ctx<'_>, name: &str, arguments: &[Expr]) -> Expr {
    let function = ctx.registry().function(name).unwrap();
    ctx.construct(function, arguments).unwrap()
}

/// A symbol declared in the standard set `domain`.
fn member(ctx: &Ctx<'_>, name: &str, domain: &str) -> Expr {
    let set = call(ctx, domain, &[]);
    let options = SymbolOptions {
        domain: Some(set),
        ..SymbolOptions::default()
    };
    ctx.symbol(name, options).unwrap()
}

#[test]
fn inverse_trigonometric_functions() {
    assert_eq!(derivative("arcsin(x)", "x", 1), "1/√(-x² + 1)");
    assert_eq!(derivative("arccos(x)", "x", 1), "-1/√(-x² + 1)");
    assert_eq!(derivative("arctan(x)", "x", 1), "1/(x² + 1)");
}

#[test]
fn hyperbolic_functions() {
    assert_eq!(derivative("sinh(x)", "x", 1), "cosh(x)");
    assert_eq!(derivative("cosh(x)", "x", 1), "sinh(x)");
    assert_eq!(derivative("tanh(x)", "x", 1), "-tanh(x)² + 1");
    assert_eq!(derivative("sinh(x)", "x", 2), "sinh(x)");
}

#[test]
fn inverse_hyperbolic_functions() {
    assert_eq!(derivative("arsinh(x)", "x", 1), "1/√(x² + 1)");
    // Two roots, not 1/√(x² - 1), which has the wrong sign where Re x < 0.
    assert_eq!(derivative("arcosh(x)", "x", 1), "1/(√(x - 1)·√(x + 1))");
    assert_eq!(derivative("artanh(x)", "x", 1), "1/(-x² + 1)");
}

#[test]
fn chain_factors() {
    assert_eq!(derivative("arcsin(x**2)", "x", 1), "2·x/√(-x⁴ + 1)");
    assert_eq!(derivative("arctan(3*x)", "x", 1), "3/(9·x² + 1)");
    assert_eq!(derivative("cosh(x**2)", "x", 1), "2·x·sinh(x²)");
    assert_eq!(derivative("tanh(2*x)", "x", 1), "2·(-tanh(2·x)² + 1)");
    assert_eq!(
        derivative("arcosh(2*x)", "x", 1),
        "2/(√(2·x - 1)·√(2·x + 1))"
    );
}

#[test]
fn arctan2_differentiates_in_either_argument() {
    assert_eq!(derivative("arctan2(y, x)", "x", 1), "-y/(x² + y²)");
    assert_eq!(derivative("arctan2(y, x)", "y", 1), "x/(x² + y²)");
    assert_eq!(derivative("arctan2(x**2, 3)", "x", 1), "6·x/(x⁴ + 9)");
    // Constant (π/4 or -3π/4) wherever it is defined.
    assert_eq!(derivative("arctan2(x, x)", "x", 1), "0  (x ≠ 0)");
}

#[test]
fn dropped_terms_keep_their_definedness() {
    assert_eq!(derivative("x + arctan(y)", "x", 1), "1  (y² + 1 ≠ 0)");
    assert_eq!(derivative("x + artanh(y)", "x", 1), "1  (-y² + 1 ≠ 0)");
    assert_eq!(derivative("x + tanh(y)", "x", 1), "1  (cosh(y) ≠ 0)");
    assert_eq!(
        derivative("x + arctan2(y, z)", "x", 1),
        "1  (y ∈ ℝ, z ∈ ℝ, y² + z² ≠ 0)"
    );
}

#[test]
fn total_functions_add_no_requirement() {
    for input in [
        "x + arcsin(y)",
        "x + arccos(y)",
        "x + sinh(y)",
        "x + cosh(y)",
        "x + arsinh(y)",
        "x + arcosh(y)",
    ] {
        assert_eq!(derivative(input, "x", 1), "1", "{input}");
    }
}

#[test]
fn facts_that_prove_a_requirement_omit_it() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let y = member(ctx, "y", "Reals");
        let z = member(ctx, "z", "PositiveReals");
        for (term, expected) in [
            (call(ctx, "arctan", &[y]), "1"),
            (call(ctx, "arctan2", &[y, z]), "1"),
        ] {
            let e = ctx.add(x, term)?;
            let result = derivative_of(ctx, e, "x", 1)?;
            assert_eq!(text(ctx, result), expected);
        }
        Ok(())
    });
}

#[test]
fn requirements_the_result_states_are_not_repeated() {
    assert_eq!(derivative("x/(y**2 + 1) + arctan(y)", "x", 1), "1/(y² + 1)");
}
