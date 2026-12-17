//! The `substitute_solutions` checker: exact residuals are proved, others
//! checked at points under their case's condition.
use crate::engine::{ErrorKind, EvidenceLevel};
use crate::support::*;

#[test]
fn rational_solutions_are_proved() {
    assert_eq!(evidence(&[], "x^2 - 4", "x"), EvidenceLevel::CedarProved);
    assert_eq!(
        evidence(&[], "x + y = 3 ∧ x - y = 1", "x, y"),
        EvidenceLevel::CedarProved
    );
}

#[test]
fn parameter_cases_are_proved() {
    assert_eq!(evidence(&[], "a*x - 1", "x"), EvidenceLevel::CedarProved);
}

#[test]
fn radicals_are_proved() {
    assert_eq!(evidence(&[], "x^2 - 2", "x"), EvidenceLevel::CedarProved);
}

#[test]
#[ignore = "slow: the quadratic formula's cases are checked against the ideal of the discriminant"]
fn the_quadratic_formula_is_proved() {
    assert_eq!(
        evidence(&[], "a*x^2 + b*x + c", "x"),
        EvidenceLevel::CedarProved
    );
}

#[test]
#[ignore = "slow: root values are checked by boxes"]
fn root_values_are_checked() {
    let level = evidence(&[], "x^3 - x - 1", "x");
    assert!(
        matches!(
            level,
            EvidenceLevel::CedarProved | EvidenceLevel::NumericallyChecked
        ),
        "{level:?}"
    );
}

#[test]
#[ignore = "slow: families are checked at integer sample points by boxes"]
fn families_are_checked() {
    let level = evidence(&[], "exp(x) - 2", "x");
    assert!(
        matches!(
            level,
            EvidenceLevel::CedarProved | EvidenceLevel::NumericallyChecked
        ),
        "{level:?}"
    );
}

#[test]
fn a_wrong_solution_is_refuted() {
    let verdict = check_answer("x^2 - 4", "x", "x^2 - 9");
    assert!(
        matches!(&verdict, Err(e) if matches!(e.kind, ErrorKind::ClaimRefuted { .. })),
        "{verdict:?}"
    );
}

#[test]
fn a_missing_root_is_refuted() {
    let verdict = check_answer("x^2 - 4", "x", "x - 2");
    assert!(
        matches!(&verdict, Err(e) if matches!(e.kind, ErrorKind::ClaimRefuted { .. })),
        "{verdict:?}"
    );
}
