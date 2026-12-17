use crate::support::*;

#[test]
fn terms_go_over_the_least_common_denominator() {
    assert_eq!(after("1/x+1/y", together), "(x + y)/(x·y)");
    assert_eq!(after("1/x+1/x**2", together), "(x + 1)/x²");
}

#[test]
fn numeric_denominators_use_their_least_common_multiple() {
    assert_eq!(after("x/2+1/3", together), "(3·x + 2)/6");
    assert_eq!(after("x/4+y/6", together), "(2·y + 3·x)/12");
}

#[test]
fn numerators_are_not_expanded() {
    assert_eq!(after("(x+1)**2/y + 1", together), "(y + (x + 1)²)/y");
}

#[test]
fn expressions_without_denominators_are_unchanged() {
    assert_eq!(after("x+y", together), "x + y");
}
