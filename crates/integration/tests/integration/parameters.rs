//! Answers that depend on parameters are complete case splits.
use crate::support::*;

#[test]
#[ignore = "slow: case splits factor conditions and integrate each special case again"]
fn special_cases_come_first() {
    assert_eq!(
        integral("1/(x**2 + a)"),
        "Piecewise((-1/x, a = 0), otherwise=(-log(x - 2·a·√(-1/(4·a)))·√(-1/(4·a)) + log(x + 2·a·√(-1/(4·a)))·√(-1/(4·a))  (¬(x - 2·a·√(-1/(4·a)) ∈ NonpositiveReals), ¬(x + 2·a·√(-1/(4·a)) ∈ NonpositiveReals))))"
    );
    assert_eq!(
        integral("1/(a*x + 1)"),
        "Piecewise((x, a = 0), otherwise=(log(x + 1/a)/a  (¬(x + 1/a ∈ NonpositiveReals))))"
    );
}

#[test]
#[ignore = "slow: case splits factor conditions and integrate each special case again"]
fn real_parameters_split_by_sign() {
    assert_eq!(
        integral_declared(&[("x", "Reals"), ("a", "Reals")], "1/(x**2 + a)", "x"),
        "Piecewise((-1/x, a = 0), (-log(|-x + 2·a·√(-1/(4·a))|)·√(-1/(4·a)) + log(|x + 2·a·√(-1/(4·a))|)·√(-1/(4·a)), -1/(4·a) > 0), otherwise=(2·arctan(x/(2·a·√(1/(4·a))))·√(1/(4·a))  (a ≠ 0)))"
    );
}

#[test]
#[ignore = "slow: case splits factor conditions and integrate each special case again"]
fn several_parameters() {
    assert_eq!(
        integral("1/(a + b*x**2)"),
        "Piecewise((x/a, b = 0), (-1/(b·x), a = 0), otherwise=(-log(x - 2·a·√(-1/(4·a·b)))·√(-1/(4·a·b)) + log(x + 2·a·√(-1/(4·a·b)))·√(-1/(4·a·b))  (¬(x - 2·a·√(-1/(4·a·b)) ∈ NonpositiveReals), ¬(x + 2·a·√(-1/(4·a·b)) ∈ NonpositiveReals))))"
    );
}

#[test]
#[ignore = "slow: case splits factor conditions and integrate each special case again"]
fn unsolvable_cases_stay_unevaluated() {
    // a² + 1 = 0 has no parameter to solve for linearly: its branch is the
    // unevaluated integral.
    let result = integral("1/((a**2 + 1)*x**2 + 1)");
    assert_eq!(
        result,
        "Piecewise(((-log(x - 2·√(-1/(4·a² + 4)))·√(-1/(4·a² + 4)) + log(x + 2·√(-1/(4·a² + 4)))·√(-1/(4·a² + 4))  (¬(x - 2·√(-1/(4·a² + 4)) ∈ NonpositiveReals), ¬(x + 2·√(-1/(4·a² + 4)) ∈ NonpositiveReals))), a² + 1 ≠ 0), otherwise=integral(1/((a² + 1)·x² + 1), x))"
    );
}
