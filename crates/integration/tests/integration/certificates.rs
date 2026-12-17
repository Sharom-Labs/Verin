use crate::support::*;
use cedar::EvidenceLevel;

#[test]
fn a_polynomial_answer_is_proved_exactly() {
    assert_eq!(evidence(&[], "x**2 + 3*x + 1"), EvidenceLevel::CedarProved);
}

#[test]
fn a_logarithm_is_proved_exactly() {
    assert_eq!(evidence(&[], "1/x"), EvidenceLevel::CedarProved);
}

#[test]
fn a_rational_part_is_proved_exactly() {
    assert_eq!(
        evidence(&[], "(3*x**2 + 1)/(x**3 + x)**2"),
        EvidenceLevel::CedarProved
    );
}

#[test]
#[ignore = "slow: several answers, each differentiated and read exactly"]
fn rational_answers_are_proved_exactly() {
    for input in ["1/(x**2 + 1)", "(x**2 - 1)/(x - 1)"] {
        assert_eq!(evidence(&[], input), EvidenceLevel::CedarProved, "{input}");
    }
    let real = &[("x", "Reals")];
    for input in ["1/x", "1/(x**2 - 1)", "1/(x**2 + 1)", "1/(x**3 + 1)"] {
        assert_eq!(evidence(real, input), EvidenceLevel::CedarProved, "{input}");
    }
}

#[test]
#[ignore = "slow: root values and parameters are checked by boxes"]
fn other_answers_are_checked_at_points() {
    assert_eq!(
        evidence(&[], "1/(x**3 + x + 1)"),
        EvidenceLevel::NumericallyChecked
    );
    assert_eq!(evidence(&[], "x**n"), EvidenceLevel::NumericallyChecked);
    assert_eq!(
        evidence(&[], "1/(x**2 + a)"),
        EvidenceLevel::NumericallyChecked
    );
    assert_eq!(
        evidence(&[("x", "Reals"), ("a", "Reals")], "1/(x**2 + a)"),
        EvidenceLevel::NumericallyChecked
    );
}
