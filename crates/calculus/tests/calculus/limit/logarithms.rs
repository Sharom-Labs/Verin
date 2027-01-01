//! Logarithms of the variable in a denominator: the leading coefficient
//! still varies, so it is not the limit.

use crate::engine::*;

use super::wrong;

#[test]
fn quotients_of_logarithms_at_infinity() {
    let both = LimitSide::Both;
    wrong(&[
        ("log(x + 1)/log(x)", "infinity", both, "1"),
        ("log(x^2 + 1)/log(x)", "infinity", both, "2"),
    ]);
}

#[test]
fn quotients_by_a_sum_with_a_logarithm_at_infinity() {
    let both = LimitSide::Both;
    wrong(&[
        ("log(x)/(log(x) + 1)", "infinity", both, "1"),
        ("log(x)/(log(x)^2 + 1)", "infinity", both, "0"),
    ]);
}

#[test]
fn a_reciprocal_logarithm_at_infinity() {
    let both = LimitSide::Both;
    wrong(&[
        ("1/log(x)", "infinity", both, "0"),
        ("1/log(x)", "-infinity", both, "0"),
    ]);
}

#[test]
fn quotients_of_logarithms_at_a_finite_point() {
    wrong(&[
        ("1/log(x)", "0", LimitSide::Right, "0"),
        ("1/(x^(1/3)*log(x))", "0", LimitSide::Right, "-∞"),
        ("log(2*x)/log(x)", "0", LimitSide::Right, "1"),
    ]);
}

#[test]
fn quotients_of_logarithms_left_of_their_branch_point() {
    wrong(&[
        ("1/log(x)", "0", LimitSide::Left, "0"),
        ("(x + 1)/log(x)", "0", LimitSide::Left, "0"),
    ]);
}
