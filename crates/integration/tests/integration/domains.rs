//! Antiderivatives follow the variable's domain.
use crate::support::*;

#[test]
fn a_real_variable_takes_the_magnitude() {
    assert_eq!(real_integral("1/x"), "log(|x|)");
    assert_eq!(
        real_integral("1/(x**2 - 1)"),
        "-log(|x + 1|)/2 + log(|x - 1|)/2"
    );
    assert_eq!(
        real_integral("1/(x**2 - 2)"),
        "-log(|x + √2|)·√2/4 + log(|x - √2|)·√2/4"
    );
}

#[test]
fn a_positive_variable_needs_no_magnitude() {
    assert_eq!(
        integral_declared(&[("x", "PositiveReals")], "1/x", "x"),
        "log(x)"
    );
}

#[test]
fn conjugate_residues_become_arctangents() {
    assert_eq!(real_integral("1/(x**2 + 1)"), "arctan(x)");
}

#[test]
fn an_irrational_pair_becomes_an_arctangent() {
    assert_eq!(real_integral("1/(x**2 + 2)"), "arctan(x·√2/2)·√2/2");
}

#[test]
fn real_and_conjugate_residues_together() {
    assert_eq!(
        real_integral("1/(x**3 + 1)"),
        "-log(x² - x + 1)/6 + arctan(2·(x - 1/2)·√3/3)·√3/3 + log(|x + 1|)/3"
    );
}

#[test]
#[ignore = "slow: three arctangents from a degree-six denominator"]
fn rioboo_avoids_spurious_jumps() {
    // Bronstein's example: arctangents of polynomials, continuous on the
    // whole real line, not `2 arctan` of a quotient with real poles.
    assert_eq!(
        real_integral("(x**4 - 3*x**2 + 6)/(x**6 - 5*x**4 + 5*x**2 + 4)"),
        "(2·arctan(x) + 2·arctan(x⁵/2 - 3·x³/2 + x/2) + 2·arctan(x³))/2"
    );
}
