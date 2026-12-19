//! Derivatives of the named elementary functions: the inverse
//! trigonometric functions, `arctan_xy`, and the hyperbolic functions and
//! their inverses.

use crate::engine::*;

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
    let off = "(¬(-x² + 1 ∈ NonpositiveReals))";
    assert_eq!(
        derivative("arcsin(x)", "x", 1),
        format!("1/√(-x² + 1)  {off}")
    );
    assert_eq!(
        derivative("arccos(x)", "x", 1),
        format!("-1/√(-x² + 1)  {off}")
    );
    assert_eq!(
        derivative("arctan(x)", "x", 1),
        "1/(x² + 1)  (¬(x² + 1 ∈ NonpositiveReals))"
    );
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
    assert_eq!(
        derivative("arsinh(x)", "x", 1),
        "1/√(x² + 1)  (¬(x² + 1 ∈ NonpositiveReals))"
    );
    // Two roots, not 1/√(x² - 1), which has the wrong sign where Re x < 0.
    assert_eq!(
        derivative("arcosh(x)", "x", 1),
        "1/(√(x - 1)·√(x + 1))  (¬(x - 1 ∈ NonpositiveReals))"
    );
    assert_eq!(
        derivative("artanh(x)", "x", 1),
        "1/(-x² + 1)  (¬(-x² + 1 ∈ NonpositiveReals))"
    );
}

#[test]
fn chain_factors() {
    // Along a real x, the real arguments stay on the real line: no cut guard.
    assert_eq!(real_derivative("arcsin(x**2)", 1), "2·x/√(-x⁴ + 1)");
    assert_eq!(real_derivative("arctan(3*x)", 1), "3/(9·x² + 1)");
    assert_eq!(real_derivative("cosh(x**2)", 1), "2·x·sinh(x²)");
    assert_eq!(real_derivative("tanh(2*x)", 1), "2·(-tanh(2·x)² + 1)");
    assert_eq!(
        real_derivative("arcosh(2*x)", 1),
        "2/(√(2·x - 1)·√(2·x + 1))"
    );
}

#[test]
fn arctan2_differentiates_in_either_argument() {
    assert_eq!(derivative("arctan(x=x, y=y)", "x", 1), "-y/(x² + y²)");
    // Across the cut y = 0, x ≤ 0 the angle jumps by 2π.
    assert_eq!(
        derivative("arctan(x=x, y=y)", "y", 1),
        "x/(x² + y²)  (x > 0 ∨ y ≠ 0)"
    );
    assert_eq!(derivative("arctan(x=3, y=x**2)", "x", 1), "6·x/(x⁴ + 9)");
    // Constant (π/4 or -3π/4) wherever it is defined.
    assert_eq!(derivative("arctan(x=x, y=x)", "x", 1), "0  (x ≠ 0)");
}

#[test]
fn dropped_terms_keep_their_definedness() {
    assert_eq!(derivative("x + arctan(y)", "x", 1), "1  (y² + 1 ≠ 0)");
    assert_eq!(derivative("x + artanh(y)", "x", 1), "1  (-y² + 1 ≠ 0)");
    assert_eq!(derivative("x + tanh(y)", "x", 1), "1  (cosh(y) ≠ 0)");
    assert_eq!(
        derivative("x + arctan(x=z, y=y)", "x", 1),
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
            (call(ctx, "arctan_xy", &[z, y]), "1"),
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
