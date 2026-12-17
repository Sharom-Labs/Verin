use crate::support::*;

#[test]
fn polynomials_term_by_term() {
    assert_eq!(integral("x**2 + 3*x + 1"), "x³/3 + 3·x²/2 + x");
    assert_eq!(integral("0"), "0");
    assert_eq!(integral("1"), "x");
    assert_eq!(integral("y"), "x·y");
}

#[test]
fn symbolic_coefficients() {
    assert_eq!(integral("a*x**2 + b"), "a·x³/3 + b·x");
    assert_eq!(integral("sin(a)*x"), "x²·sin(a)/2");
}

#[test]
fn unexpanded_polynomials() {
    assert_eq!(integral("(x + 1)**2"), "x³/3 + x² + x");
}

#[test]
fn a_symbolic_exponent_splits_at_minus_one() {
    assert_eq!(
        integral("x**n"),
        "Piecewise(((x^(n + 1)/(n + 1)  (n + 1 ≠ 0)), n ≠ -1), otherwise=log(x))  (¬(x ∈ NonpositiveReals))"
    );
    // Facts that exclude n = −1 leave one branch.
    assert_eq!(
        integral_declared(&[("n", "PositiveReals")], "x**n", "x"),
        "x^(n + 1)/(n + 1)  (¬(x ∈ NonpositiveReals))"
    );
}

#[test]
fn rational_exponents_carry_the_cut() {
    assert_eq!(
        integral("x**(1/2)"),
        "2·x^(3/2)/3  (¬(x ∈ NonpositiveReals))"
    );
    assert_eq!(real_integral("x**(1/2)"), "2·x^(3/2)/3  (x ≠ 0)");
}

#[test]
fn the_power_rule_method_takes_terms_as_written() {
    with_ctx(|ctx| {
        let e = parse(ctx, "3*x**2 + (x + 1)**2");
        let result = integrate_with(ctx, e, "x", "power_rule")?;
        assert_eq!(text(ctx, result), "x³ + integral((x + 1)², x)");
        Ok(())
    });
}
