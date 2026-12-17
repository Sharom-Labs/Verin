use crate::support::*;

#[test]
fn hermite_reduction_finds_the_rational_part() {
    assert_eq!(integral("1/(x - 1)**2"), "-1/(x - 1)");
    assert_eq!(integral("(3*x**2 + 1)/(x**3 + x)**2"), "-1/(x³ + x)");
    assert_eq!(integral("(x**2 - 1)/(x - 1)"), "x²/2 + x");
}

#[test]
fn rational_residues_give_logarithms() {
    assert_eq!(integral("1/x"), "log(x)  (¬(x ∈ NonpositiveReals))");
    assert_eq!(
        integral("1/(x**2 - 1)"),
        "-log(x + 1)/2 + log(x - 1)/2  (¬(x - 1 ∈ NonpositiveReals), ¬(x + 1 ∈ NonpositiveReals))"
    );
    assert_eq!(
        integral("(x + 1)/(x**2 + 2*x + 5)"),
        "log(x² + 2·x + 5)/2  (¬(x² + 2·x + 5 ∈ NonpositiveReals))"
    );
}

#[test]
fn quadratic_residues_give_radicals() {
    assert_eq!(
        integral("1/(x**2 - 2)"),
        "-log(x + √2)·√2/4 + log(x - √2)·√2/4  (¬(x - √2 ∈ NonpositiveReals), ¬(x + √2 ∈ NonpositiveReals))"
    );
    assert_eq!(
        integral("1/(x**2 + 1)"),
        "-log(x - ⅈ)·ⅈ/2 + log(x + ⅈ)·ⅈ/2  (¬(x - ⅈ ∈ NonpositiveReals), ¬(x + ⅈ ∈ NonpositiveReals))"
    );
}

#[test]
fn higher_residues_give_root_values() {
    let result = integral("1/(x**3 + x + 1)");
    assert!(result.starts_with(
        "log(x - 62·root((#1 ↦ -3·#1 + 31·#1³ - 1), 0)²/9 + 31·root((#1 ↦ -3·#1 + 31·#1³ - 1), 0)/9 + 4/9)·root((#1 ↦ -3·#1 + 31·#1³ - 1), 0)"
    ));
    assert_eq!(result.matches("root((").count(), 15);
}

#[test]
fn mixed_rational_and_logarithmic_parts() {
    assert_eq!(
        integral("1/(x**2*(x + 1))"),
        "log(x + 1) - log(x) - 1/x  (¬(x ∈ NonpositiveReals), ¬(x + 1 ∈ NonpositiveReals))"
    );
}
