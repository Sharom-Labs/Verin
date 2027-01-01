//! Limits that are values or infinities.

use crate::engine::*;

use super::{limit, one_sided, real_limit};

#[test]
fn a_continuous_expression_has_its_value() {
    assert_eq!(limit("x**2 + 3*x", "2"), "10");
    assert_eq!(limit("exp(x)*cos(x)", "0"), "1");
    assert_eq!(limit("log(x)", "2"), "log(2)");
}

#[test]
fn removable_singularities_come_from_the_leading_term() {
    assert_eq!(limit("sin(x)/x", "0"), "1");
    assert_eq!(limit("(x**2 - 1)/(x - 1)", "1"), "2");
    assert_eq!(limit("(1 - cos(x))/x**2", "0"), "1/2");
}

#[test]
fn rational_functions_at_infinity() {
    assert_eq!(limit("(x + 1)/(2*x + 3)", "infinity"), "1/2");
    assert_eq!(limit("(x**3 + 1)/(x + 3)", "-infinity"), "∞");
    assert_eq!(limit("(x + 1)/(x**2 + 3)", "infinity"), "0");
}

#[test]
fn a_pole_on_one_side_is_a_signed_infinity() {
    assert_eq!(one_sided("1/x", "0", LimitSide::Right), "∞");
    assert_eq!(one_sided("1/x", "0", LimitSide::Left), "-∞");
    assert_eq!(real_limit("1/x**2", "0", LimitSide::Both), "∞");
}

#[test]
fn a_pole_along_a_complex_variable_is_complex_infinity() {
    assert_eq!(limit("1/x", "0"), "complex_infinity");
    assert_eq!(limit("1/x**2", "0"), "complex_infinity");
}

#[test]
fn branch_points_from_the_right() {
    assert_eq!(one_sided("sqrt(x)", "0", LimitSide::Right), "0");
    assert_eq!(one_sided("x*log(x)", "0", LimitSide::Right), "0");
    assert_eq!(one_sided("x**x", "0", LimitSide::Right), "1");
    assert_eq!(one_sided("log(x)", "0", LimitSide::Right), "-∞");
}

#[test]
fn one_sided_limits_onto_a_cut_take_the_path_s_side() {
    // Along the real line onto log's cut, the principal value: log|a| + iπ.
    assert_eq!(one_sided("log(x)", "-1", LimitSide::Right), "π·ⅈ");
    assert_eq!(one_sided("log(x)", "-1", LimitSide::Left), "π·ⅈ");
    assert_eq!(real_limit("log(x)", "-1", LimitSide::Both), "π·ⅈ");
    assert_eq!(one_sided("sqrt(x)", "-4", LimitSide::Left), "2·ⅈ");
}

#[test]
fn exponentials_at_infinity() {
    assert_eq!(limit("exp(-x)", "infinity"), "0");
    assert_eq!(limit("exp(x)/x**5", "infinity"), "∞");
    assert_eq!(limit("log(x)/x", "infinity"), "0");
    assert_eq!(limit("x*exp(x)", "-infinity"), "0");
}

#[test]
fn essential_singularities_one_sided() {
    assert_eq!(one_sided("exp(-1/x)", "0", LimitSide::Right), "0");
    assert_eq!(one_sided("exp(-1/x)", "0", LimitSide::Left), "∞");
    assert_eq!(one_sided("x**2*exp(1/x)", "0", LimitSide::Right), "∞");
}

#[test]
fn a_symbolic_point_off_the_cut_is_a_condition() {
    assert_eq!(
        limit("log(x)", "a"),
        "Piecewise((log(a), ¬(a ∈ NonpositiveReals)), otherwise=limit(log(x), x, a))"
    );
    assert_eq!(limit("x**2", "a"), "a²");
}

fn taylor_subtraction(count: u128) {
    let mut factorial = 1_u128;
    let terms: Vec<_> = (0..count)
        .map(|k| {
            factorial *= k.max(1);
            format!("x^{k}/{factorial}")
        })
        .collect();
    super::with_ctx(|ctx| {
        let input = format!("(exp(x) - ({}))/x^{count}", terms.join(" + "));
        let answer = super::limit_in(ctx, &input, "0", LimitSide::Both)?;
        assert_eq!(
            answer,
            super::parse(ctx, &format!("1/{}", factorial * count))
        );
        Ok(())
    });
}

#[test]
fn a_wide_taylor_subtraction_keeps_the_first_uncancelled_term() {
    taylor_subtraction(20);
}

#[test]
#[ignore = "slow: 24 terms"]
fn a_wider_taylor_subtraction_keeps_the_first_uncancelled_term() {
    taylor_subtraction(24);
}

fn geometric_subtraction(ratio: u128) {
    let terms: Vec<_> = (0..65).map(|k| format!("x^{k}/{}", ratio.pow(k))).collect();
    super::with_ctx(|ctx| {
        let input = format!("(1/(1 - x/{ratio}) - ({}))/x^65", terms.join(" + "));
        let answer = super::limit_in(ctx, &input, "0", LimitSide::Left)?;
        assert_eq!(answer, super::parse(ctx, &format!("1/{}", ratio.pow(65))));
        Ok(())
    });
}

#[test]
fn a_wide_geometric_subtraction_keeps_the_next_term() {
    geometric_subtraction(1);
}

#[test]
#[ignore = "slow: 65 rational coefficients"]
fn a_wide_geometric_subtraction_keeps_the_odd_term_on_the_left() {
    geometric_subtraction(2);
}

#[test]
fn real_oscillation_times_a_vanishing_amplitude() {
    assert_eq!(limit("sin(x)/x", "infinity"), "0");
    assert_eq!(limit("exp(-x)*sin(exp(x))", "infinity"), "0");
    assert_eq!(real_limit("x*sin(1/x)", "0", LimitSide::Both), "0");
}

#[test]
fn a_sum_of_real_oscillations_times_a_vanishing_amplitude() {
    let input = "exp(-x)*(sin(exp(x)) + cos(log(x))^2)";
    assert_eq!(limit(input, "infinity"), "0");
}

/// These are not bounded, or the approach includes nonreal paths.
#[test]
fn unbounded_oscillation_times_a_vanishing_amplitude_is_undecided() {
    assert!(limit("tan(x)/x", "infinity").starts_with("limit("));
    assert!(limit("x*sin(1/x)", "0").starts_with("limit("));
}

/// `(1 + sin(x))^(1/x²)` grows like `exp(1/x)` from the right.
#[test]
fn a_growing_power_is_not_lost_beside_a_zero() {
    let input = "x**2*(1 + sin(x))**(1/x**2)";
    assert_ne!(one_sided(input, "0", LimitSide::Right), "0");
}
