use crate::engine::ErrorKind;
use crate::support::*;

#[test]
fn powers_of_the_variable() {
    assert_eq!(derivative("x**3", "x", 1), "3·x²");
    assert_eq!(derivative("x**3", "x", 2), "6·x");
    assert_eq!(derivative("x**3", "x", 4), "0");
    assert_eq!(derivative("x**3", "x", 0), "x³");
}

#[test]
fn sums_and_products() {
    assert_eq!(derivative("x**2 + 3*x + 1", "x", 1), "2·x + 3");
    assert_eq!(derivative("x*y", "x", 1), "y");
    assert_eq!(derivative("x*y", "z", 1), "0");
}

#[test]
fn quotients_are_negative_powers() {
    assert_eq!(derivative("1/x", "x", 1), "-1/x²");
}

#[test]
fn the_exponent_may_contain_the_variable() {
    assert_eq!(derivative("2**x", "x", 1), "log(2)·2^x");
    assert_eq!(
        derivative("x**x", "x", 1),
        "(log(x) + 1)·x^x  (¬(x ∈ NonpositiveReals))"
    );
}

#[test]
fn elementary_functions() {
    assert_eq!(derivative("exp(2*x)", "x", 1), "2·exp(2·x)");
    assert_eq!(
        derivative("log(x)", "x", 1),
        "1/x  (¬(x ∈ NonpositiveReals))"
    );
    assert_eq!(derivative("sin(x)", "x", 1), "cos(x)");
    assert_eq!(derivative("cos(x)", "x", 1), "-sin(x)");
    assert_eq!(derivative("tan(x)", "x", 1), "tan(x)² + 1");
    assert_eq!(derivative("sin(x)", "x", 2), "-sin(x)");
}

#[test]
fn chain_rule_through_compositions() {
    assert_eq!(derivative("sin(x**2)", "x", 1), "2·x·cos(x²)");
    assert_eq!(
        derivative("sqrt(x)", "x", 1),
        "1/(2·√x)  (¬(x ∈ NonpositiveReals))"
    );
}

#[test]
fn dropped_terms_keep_their_definedness() {
    assert_eq!(derivative("x + log(y)", "x", 1), "1  (y ≠ 0)");
    assert_eq!(derivative("x + 1/h", "x", 1), "1  (h ≠ 0)");
}

#[test]
fn requirements_the_result_states_are_not_repeated() {
    assert_eq!(derivative("x/h + 1/h", "x", 1), "1/h");
}

#[test]
fn input_guards_stay() {
    with_ctx(|ctx| {
        let e = parse(ctx, "x**2*y/y");
        let result = derivative_of(ctx, e, "x", 1)?;
        assert_eq!(text(ctx, result), "2·x  (y ≠ 0)");
        Ok(())
    });
}

#[test]
fn constants_differentiate_to_zero() {
    assert_eq!(derivative("pi + E", "x", 1), "0");
    assert_eq!(derivative("5", "x", 1), "0");
}

#[test]
fn the_variable_must_be_a_symbol() {
    assert_eq!(
        derivative_error("x**2", "2*x"),
        ErrorKind::InvalidArgument {
            parameter: "variable".into()
        }
    );
}

#[test]
fn matrices_differentiate_entry_by_entry() {
    with_ctx(|ctx| {
        let m = matrix(ctx, &[&["x**2", "y"], &["sin(x)", "1"]]);
        let result = derivative_of(ctx, m, "x", 1)?;
        assert_eq!(text(ctx, result), "matrix((2·x, 0), (cos(x), 0))");
        Ok(())
    });
}
