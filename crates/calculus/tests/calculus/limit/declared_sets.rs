//! A variable with a declared sign approaches only points its set reaches.

use crate::engine::*;

use super::limit_declared;

fn positive(input: &str, to: &str, side: LimitSide) -> String {
    limit_declared(&[("x", "PositiveReals"), ("a", "Reals")], input, to, side)
}

#[test]
fn a_point_outside_the_declared_set_is_not_evaluated() {
    // abs(x) is x for a positive x, but tends to 1 at -1 and to infinity at -infinity.
    for (to, side) in [
        ("-1", LimitSide::Both),
        ("-infinity", LimitSide::Both),
        ("0", LimitSide::Left),
    ] {
        let found = positive("abs(x)", to, side);
        assert!(found.starts_with("limit("), "{to}: {found}");
    }
    let found = limit_declared(&[("x", "NegativeReals")], "abs(x)", "1", LimitSide::Both);
    assert!(found.starts_with("limit("), "{found}");
}

#[test]
fn a_point_the_declared_set_reaches_is_evaluated() {
    assert_eq!(positive("abs(x)", "2", LimitSide::Both), "2");
    assert_eq!(positive("abs(x)/x", "0", LimitSide::Right), "1");
    assert_eq!(positive("1/x", "0", LimitSide::Right), "∞");
    assert_eq!(positive("1/x", "infinity", LimitSide::Both), "0");
}

#[test]
fn an_unknown_point_is_a_condition() {
    let found = positive("abs(x)", "a", LimitSide::Both);
    assert!(
        found.starts_with("Piecewise((a, a ≥ 0), otherwise=limit("),
        "{found}"
    );
}
