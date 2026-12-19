//! Branch-cut guards: rules that hold only off a cut say so, and facts
//! drop the guard where they prove it.

use crate::engine::*;

use crate::support::*;

#[test]
fn each_cut_is_a_guard() {
    for (input, expected) in [
        ("log(x)", "1/x  (¬(x ∈ NonpositiveReals))"),
        ("x**(1/3)", "1/(3·x^(2/3))  (¬(x ∈ NonpositiveReals))"),
        ("x**y", "y·x^(y - 1)  (¬(x ∈ NonpositiveReals))"),
        (
            "log(sin(x))",
            "cos(x)/sin(x)  (¬(sin(x) ∈ NonpositiveReals))",
        ),
    ] {
        assert_eq!(derivative(input, "x", 1), expected, "{input}");
    }
}

#[test]
fn no_cut_no_guard() {
    // Integer exponents, a constant base, and entire functions.
    for (input, expected) in [
        ("x**-3", "-3/x⁴"),
        ("2**x", "log(2)·2^x"),
        ("exp(x)*sin(x)", "cos(x)·exp(x) + exp(x)·sin(x)"),
        ("arcsin(y) + x", "1"),
    ] {
        assert_eq!(derivative(input, "x", 1), expected, "{input}");
    }
    assert_eq!(
        derivative_declared(&[("n", "Integers")], "x**n", "x", 1),
        "n·x^(n - 1)"
    );
}

#[test]
fn positive_arguments_drop_the_guard() {
    let positive = [("x", "PositiveReals")];
    for (input, expected) in [
        ("log(x)", "1/x"),
        ("x**(3/2)", "3·√x/2"),
        ("x**x", "(log(x) + 1)·x^x"),
    ] {
        assert_eq!(
            derivative_declared(&positive, input, "x", 1),
            expected,
            "{input}"
        );
    }
}

#[test]
fn arctan2_needs_no_guard_off_its_cut() {
    // `y` constant: the path never crosses the cut; `y` nonzero: never on it.
    assert_eq!(derivative("arctan(x=x, y=y)", "x", 1), "-y/(x² + y²)");
    assert_eq!(
        derivative_declared(
            &[("y", "NegativeReals"), ("x", "Reals")],
            "arctan(x=x**2, y=y)",
            "x",
            1
        ),
        "-2·x·y/(x⁴ + y²)"
    );
}

#[test]
fn real_arguments_along_a_real_variable_drop_the_guard() {
    // The path stays on the real line, where each function is continuous
    // wherever its formula is defined; `x**(3/2)` keeps `x ≠ 0`.
    for (input, expected) in [
        ("log(x)", "1/x"),
        ("sqrt(x)", "1/(2·√x)"),
        ("x**(3/2)", "3·√x/2  (x ≠ 0)"),
        ("x**x", "(log(x) + 1)·x^x"),
        ("arcsin(x)", "1/√(-x² + 1)"),
        ("arcosh(x)", "1/(√(x - 1)·√(x + 1))"),
    ] {
        assert_eq!(real_derivative(input, 1), expected, "{input}");
    }
}

#[test]
fn a_complex_argument_along_a_real_variable_keeps_the_guard() {
    let symbols = [("t", "Reals")];
    assert_eq!(
        derivative_declared(&symbols, "log(t + I)", "t", 1),
        "1/(t + ⅈ)  (¬(t + ⅈ ∈ NonpositiveReals))"
    );
    assert_eq!(
        derivative_declared(&symbols, "phase(t + z)", "t", 1),
        "imaginary_part(1/(t + z))  (¬(t + z ∈ NonpositiveReals))"
    );
    // The angle jumps where y crosses 0 with x < 0, even along the reals.
    assert_eq!(
        derivative_declared(
            &[("t", "Reals"), ("x", "Reals")],
            "arctan(x=x, y=t)",
            "t",
            1
        ),
        "x/(t² + x²)  (x > 0 ∨ t ≠ 0)"
    );
}

#[test]
fn higher_orders_and_jacobians_keep_the_guard() {
    assert_eq!(
        derivative("sqrt(x)", "x", 2),
        "-1/(4·x^(3/2))  (¬(x ∈ NonpositiveReals))"
    );
    with_ctx(|ctx| {
        let v = matrix(ctx, &[&["log(x)"], &["x*y"]]);
        let result = jacobian(ctx, v, &["x", "y"])?;
        assert_eq!(
            text(ctx, result),
            "matrix((1/x, 0), (y, x))  (¬(x ∈ NonpositiveReals))"
        );
        Ok(())
    });
}

#[test]
fn a_cut_guard_stays_on_its_branch() {
    assert_eq!(
        derivative("Piecewise((log(x), y > 0), otherwise=x**2)", "x", 1),
        "Piecewise(((1/x  (¬(x ∈ NonpositiveReals))), y > 0), otherwise=2·x)"
    );
}

#[test]
#[ignore = "slow: root boxes at most points"]
fn a_cut_guard_on_a_branch_checks() {
    with_ctx(|ctx| {
        let input = "Piecewise((sqrt(x), y > 0), otherwise=x**2)";
        let result = derivative_of(ctx, parse(ctx, input), "x", 1)?;
        let checkers = ctx
            .registry()
            .checkers(ctx.operation("derivative").unwrap());
        let inputs = [
            Value::Expr(parse(ctx, input)),
            Value::Expr(parse(ctx, "x")),
            Value::Integer(Integer::from_i64(1)),
        ];
        let level = checkers[0](ctx, &inputs, &Value::Expr(result))?;
        assert_eq!(level, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}
