//! One-sided limits onto a branch cut along a path that leaves the real
//! line: the side of the cut the path is on decides the value.

use crate::engine::*;

use super::wrong;

#[test]
fn logarithms_below_the_cut() {
    let (left, right) = (LimitSide::Left, LimitSide::Right);
    wrong(&[
        ("log(-1 + I*x)", "0", left, "-π·ⅈ"),
        ("log(-1 + I*x)", "0", right, "π·ⅈ"),
        ("log(-1 - I*x)", "0", right, "-π·ⅈ"),
        ("log(-1 + I*x + x^2)", "0", left, "-π·ⅈ"),
    ]);
}

#[test]
fn roots_below_the_cut() {
    let (left, right) = (LimitSide::Left, LimitSide::Right);
    wrong(&[
        ("sqrt(-1 - I*x)", "0", right, "-ⅈ"),
        ("sqrt(-1 + I*x)", "0", left, "-ⅈ"),
        ("sqrt(-4 + I*x^3)", "0", left, "-2·ⅈ"),
        ("sqrt(-1 - I/x)", "infinity", LimitSide::Both, "-ⅈ"),
    ]);
}

#[test]
fn a_path_through_the_cut_has_no_limit() {
    let got = super::real_limit("log(-1 + I*x)", "0", LimitSide::Both);
    assert!(got.starts_with("no_limit("), "{got}");
}

#[test]
fn a_real_path_onto_the_cut_keeps_the_principal_value() {
    let left = LimitSide::Left;
    wrong(&[
        ("log(-1 + x + x^2)", "0", left, "π·ⅈ"),
        ("sqrt(-4 + sin(x))", "0", left, "2·ⅈ"),
        ("log(-1 - exp(-x))", "infinity", LimitSide::Both, "π·ⅈ"),
    ]);
}

#[test]
fn a_root_of_a_factored_complex_path() {
    // Below the cut, so the limit is ⅈ, not the principal -ⅈ: undecided.
    let got = super::real_limit("(exp(x^(1/3))*(x - 1))^(-1/2)", "0", LimitSide::Left);
    assert_eq!(got, "limit(1/√((x - 1)·exp(∛x)), x, 0, -1)");
}
