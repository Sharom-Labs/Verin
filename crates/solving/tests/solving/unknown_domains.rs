//! Equations solved through inverse functions keep only the solutions in
//! the unknown's declared domain, and an exponential is never zero.
use crate::support::*;

fn wrong(rows: &[(&str, &str, &str)]) {
    let mut differences = String::new();
    for &(set, input, answer) in rows {
        let got = solved_declared(&[("x", set)], input, "x");
        if got != answer {
            differences.push_str(&format!("{input}, x in {set}: {got}, not {answer}\n"));
        }
    }
    assert!(differences.is_empty(), "{differences}");
}

#[test]
fn an_exponential_is_never_zero() {
    wrong(&[
        ("Complexes", "exp(x)", "FiniteSet()"),
        ("Reals", "exp(x)", "FiniteSet()"),
        ("Complexes", "x*exp(x)", "FiniteSet(0)"),
    ]);
}

#[test]
fn a_factor_that_is_an_exponential_adds_no_solution() {
    wrong(&[
        ("Reals", "exp(x)*(x - 1)", "FiniteSet(1)"),
        ("Complexes", "exp(-1/x^2)", "FiniteSet()"),
        ("Complexes", "-3*exp(2*x)", "FiniteSet()"),
    ]);
}

#[test]
fn periodic_solutions_follow_the_domain() {
    // Which members of the family are in the set is not decided.
    wrong(&[
        ("Integers", "sin(x)", "solve((sin(x) = 0,), (x,))"),
        ("Integers", "cos(x) - 1", "solve((cos(x) - 1 = 0,), (x,))"),
        ("PositiveReals", "sin(x)", "solve((sin(x) = 0,), (x,))"),
    ]);
    assert_eq!(
        solved_declared(&[("x", "Reals")], "sin(x)", "x"),
        "ImageSet(_0·π, _0)"
    );
}

#[test]
fn exponential_and_logarithmic_solutions_follow_the_domain() {
    wrong(&[
        ("PositiveReals", "exp(x) - 1/2", "FiniteSet()"),
        ("PositiveReals", "exp(x) - 2", "FiniteSet(log(2))"),
        ("Integers", "exp(x) - 1", "FiniteSet(0)"),
        ("NegativeReals", "log(x)", "FiniteSet()"),
    ]);
}

#[test]
fn a_quadratic_in_an_exponential_follows_the_domain() {
    wrong(&[(
        "PositiveReals",
        "exp(2*x) - 3*exp(x) + 2",
        "FiniteSet(log(2))",
    )]);
}

#[test]
fn eliminated_unknowns_follow_the_domain() {
    assert_eq!(
        solved_declared(&[("p", "PositiveReals")], "p + y = 0 ∧ y^2 = 1", "p,y"),
        "FiniteSet((1, -1))"
    );
}

#[test]
fn roots_of_a_cubic_are_tested_in_the_denominators() {
    wrong(&[(
        "Reals",
        "1/x + x^2 + 1",
        "FiniteSet(root((t ↦ t + t³ + 1), 0))",
    )]);
}

#[test]
#[ignore = "slow: isolates complex roots"]
fn complex_roots_are_tested_in_the_denominators() {
    wrong(&[(
        "Complexes",
        "1/(x - 1) + 1 - x^3",
        "FiniteSet(0, root((t ↦ -t² + t³ - 1), 0), root((t ↦ -t² + t³ - 1), 1), root((t ↦ -t² + t³ - 1), 2))",
    )]);
}

#[test]
fn roots_are_tested_in_nested_denominators() {
    wrong(&[(
        "Reals",
        "(1/(x - 1/2) - x^3)/x^3",
        "FiniteSet(root((t ↦ -t³ + 2·t⁴ - 2), 0), root((t ↦ -t³ + 2·t⁴ - 2), 1))",
    )]);
}

#[test]
fn an_equation_polynomial_algebra_cannot_read_is_unsolved() {
    for set in ["Complexes", "Reals", "PositiveReals"] {
        let got = solved_declared(&[("x", set)], "gamma_function(x) - 1", "x");
        assert!(got.starts_with("solve("), "x in {set}: {got}");
    }
}

#[test]
fn an_identity_that_is_not_recognized_is_unsolved() {
    let got = solved("(exp(x) + 1)^2 - exp(2*x) - 2*exp(x) - 1", "x");
    assert!(got.starts_with("solve("), "{got}");
}
