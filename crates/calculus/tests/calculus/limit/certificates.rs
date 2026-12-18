//! The `limit_leading_terms` checker: answers the engine gives are proved
//! (or checked at boxes), wrong claims are refuted, and methods it can't
//! follow are unsupported.

use crate::engine::*;

use super::limit_in;
use crate::support::{declare, parse, with_ctx};

fn side_text(side: LimitSide) -> &'static str {
    match side {
        LimitSide::Left => "left",
        LimitSide::Right => "right",
        LimitSide::Both => "both",
    }
}

/// The checker's verdict on `claimed` (the engine's answer when `None`).
fn verdict(
    symbols: &[(&str, &str)],
    input: &str,
    to: &str,
    side: LimitSide,
    claimed: Option<&str>,
) -> Result<EvidenceLevel, ErrorKind> {
    let mut outcome = Err(ErrorKind::Internal);
    with_ctx(|ctx| {
        declare(ctx, symbols);
        let result = match claimed {
            Some(text) => parse(ctx, text),
            None => limit_in(ctx, input, to, side)?,
        };
        let checkers = ctx.registry().checkers(ctx.operation("limit").unwrap());
        let inputs = [
            Value::Expr(parse(ctx, input)),
            Value::Expr(parse(ctx, "x")),
            Value::Expr(parse(ctx, to)),
            Value::Text(side_text(side).into()),
        ];
        outcome = checkers[0](ctx, &inputs, &Value::Expr(result)).map_err(|error| error.kind);
        Ok(())
    });
    outcome
}

fn proved(input: &str, to: &str, side: LimitSide) -> bool {
    verdict(&[], input, to, side, None) == Ok(EvidenceLevel::CedarProved)
}

fn refuted(input: &str, to: &str, side: LimitSide, claimed: &str) -> bool {
    matches!(
        verdict(&[], input, to, side, Some(claimed)),
        Err(ErrorKind::ClaimRefuted { .. })
    )
}

#[test]
fn rational_quotients_are_proved() {
    assert!(proved("(x**2 - 1)/(x - 1)", "1", LimitSide::Both));
    assert!(proved("x**2 + 3*x", "2", LimitSide::Both));
}

#[test]
fn analytic_quotients_are_proved() {
    assert!(proved("sin(x)/x", "0", LimitSide::Both));
    assert!(proved("tan(x)/x", "0", LimitSide::Both));
    assert!(proved("(1 - cos(x))/x**2", "0", LimitSide::Both));
}

#[test]
fn poles_prove_their_direction() {
    assert!(proved("1/x", "0", LimitSide::Right));
    assert!(proved("1/x", "0", LimitSide::Left));
    assert!(proved("1/x", "0", LimitSide::Both));
    assert_eq!(
        verdict(&[("x", "Reals")], "1/x", "0", LimitSide::Both, None),
        Ok(EvidenceLevel::CedarProved)
    );
}

#[test]
fn opposite_poles_must_name_the_same_problem() {
    assert_eq!(
        verdict(
            &[("x", "Reals")],
            "1/x",
            "0",
            LimitSide::Both,
            Some("no_limit(x, x, 0, one_sided_limits(-infinity, infinity))")
        ),
        Ok(EvidenceLevel::Unsupported)
    );
}

#[test]
fn left_and_right_analytic_poles_replay_after_cancellation() {
    assert_eq!(
        verdict(&[], "(exp(x)-1)/x^4", "0", LimitSide::Left, None),
        Ok(EvidenceLevel::CedarProved)
    );
    assert!(proved("(cos(x)-1)/x^4", "0", LimitSide::Right));
    assert!(refuted("(exp(x)-1)/x^4", "0", LimitSide::Left, "infinity"));
}

#[test]
fn rational_functions_at_infinity_are_proved() {
    assert!(proved("(x + 1)/(2*x + 3)", "infinity", LimitSide::Both));
    assert!(proved("(x**3 + 1)/(x + 3)", "-infinity", LimitSide::Both));
    assert!(proved("(x + 1)/(x**2 + 3)", "infinity", LimitSide::Both));
}

#[test]
fn values_that_are_not_rational_are_checked_with_boxes() {
    assert_eq!(
        verdict(&[], "log(x)", "2", LimitSide::Both, None),
        Ok(EvidenceLevel::NumericallyChecked)
    );
    // Onto the cut along a real variable (the jets' cut rule needs the
    // argument real by its facts).
    assert_eq!(
        verdict(&[("x", "Reals")], "log(x)", "-1", LimitSide::Right, None),
        Ok(EvidenceLevel::NumericallyChecked)
    );
}

#[test]
fn wrong_claims_are_refuted() {
    assert!(refuted("sin(x)/x", "0", LimitSide::Both, "2"));
    assert!(refuted("1/x", "0", LimitSide::Right, "-infinity"));
    assert!(refuted(
        "(x + 1)/(2*x + 3)",
        "infinity",
        LimitSide::Both,
        "1"
    ));
    assert!(refuted(
        "(x**2 - 1)/(x - 1)",
        "1",
        LimitSide::Both,
        "infinity"
    ));
}

#[test]
fn guarded_inputs_are_unsupported() {
    // sqrt(x)^2 is x where x ∈ ... : a guard the jets would not read.
    assert_eq!(
        verdict(&[], "x*x**(-1)", "0", LimitSide::Both, Some("1")),
        Ok(EvidenceLevel::Unsupported)
    );
}

#[test]
fn other_methods_are_unsupported() {
    assert_eq!(
        verdict(&[], "x*log(x)", "0", LimitSide::Right, None),
        Ok(EvidenceLevel::Unsupported)
    );
    assert_eq!(
        verdict(&[], "exp(-x)", "infinity", LimitSide::Both, None),
        Ok(EvidenceLevel::Unsupported)
    );
}

#[test]
#[ignore = "slow: seven limits and their checks, about 3 ms"]
fn the_engine_s_answers_are_confirmed() {
    let items = [
        ("(exp(x) - 1)/x", "0", LimitSide::Both),
        ("tan(x)/x", "0", LimitSide::Both),
        ("x**2*exp(x)/(1 - cos(x))", "0", LimitSide::Both),
        ("sin(x)/x**3", "0", LimitSide::Right),
        ("(x**3 - 8)/(x**2 - 4)", "2", LimitSide::Both),
        ("(2*x**2 + 1)/(x**2 - x)", "-infinity", LimitSide::Both),
        ("exp(x)*cos(x)", "1/2", LimitSide::Left),
    ];
    for (input, to, side) in items {
        let level = verdict(&[], input, to, side, None);
        assert!(
            matches!(
                level,
                Ok(EvidenceLevel::CedarProved | EvidenceLevel::NumericallyChecked)
            ),
            "{input} at {to}: {level:?}"
        );
    }
}
