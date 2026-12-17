//! Results pass the checkers `cedar-checking` registers, and recorded
//! certificates check exactly.

use cedar_checking::{RecordedStep, check_certificate, record};
use cedar_kernel::*;

use crate::support::*;

fn checked(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Expr],
    output: Expr,
) -> Result<EvidenceLevel, Error> {
    let id = ctx.operation(operation).unwrap();
    let inputs: Vec<Value> = inputs.iter().map(|&e| Value::Expr(e)).collect();
    let checker = ctx.registry().checkers(id)[0];
    checker(ctx, &inputs, &Value::Expr(output))
}

/// `operation(input)` passes its registered checker at `CedarProved`.
fn assert_proved(operation: &str, input: &str) {
    with_checked_ctx(|ctx| {
        let e = parse(ctx, input);
        let Value::Expr(result) = ctx.call_named(operation, &[Value::Expr(e)])? else {
            panic!("{operation} returned something other than an expression");
        };
        assert_eq!(
            checked(ctx, operation, &[e], result)?,
            EvidenceLevel::CedarProved,
            "{operation}({input})"
        );
        Ok(())
    });
}

#[test]
fn expansions_are_proved_exactly() {
    assert_proved("expand", "(x+y+1)**3");
}

#[test]
fn factorizations_are_proved_exactly() {
    assert_proved("factor", "x**4-1");
}

#[test]
fn cancellations_are_proved_exactly_with_their_guards() {
    assert_proved("cancel", "(x**2-1)/(x-1)");
}

#[test]
fn cancellations_of_inverted_denominators_are_proved_exactly() {
    assert_proved("cancel", "1/(1/(x+1)+1)");
}

#[test]
fn common_denominators_are_proved_exactly() {
    assert_proved("together", "1/x+1/y");
}

#[test]
fn a_dropped_guard_is_not_proved() {
    with_checked_ctx(|ctx| {
        let e = parse(ctx, "(x**2-1)/(x-1)");
        let wrong = parse(ctx, "x+1");
        assert_ne!(
            checked(ctx, "cancel", &[e], wrong)?,
            EvidenceLevel::CedarProved
        );
        Ok(())
    });
}

#[test]
fn a_wrong_expansion_is_refuted() {
    with_checked_ctx(|ctx| {
        let e = parse(ctx, "(x+1)**2");
        let wrong = parse(ctx, "x**2+1");
        assert!(matches!(
            checked(ctx, "expand", &[e], wrong),
            Err(Error {
                kind: ErrorKind::ClaimRefuted { .. },
                ..
            })
        ));
        Ok(())
    });
}

#[test]
fn gcds_are_proved_and_wrong_ones_refuted() {
    with_checked_ctx(|ctx| {
        let (a, b) = (parse(ctx, "x**2-1"), parse(ctx, "x**2+2*x+1"));
        let g = gcd(ctx, a, b)?;
        assert_eq!(checked(ctx, "gcd", &[a, b], g)?, EvidenceLevel::CedarProved);
        let one = parse(ctx, "1");
        assert!(checked(ctx, "gcd", &[a, b], one).is_err());
        let (c, d) = (parse(ctx, "x**2*y+x*y"), parse(ctx, "x*y**2+y**2"));
        let h = gcd(ctx, c, d)?;
        assert_eq!(
            checked(ctx, "gcd", &[c, d], h)?,
            EvidenceLevel::Inconclusive
        );
        Ok(())
    });
}

/// Records `body`, then checks its one certificate exactly.
fn assert_certificate_proved(body: impl FnOnce(&Ctx<'_>) -> Result<Expr, Error>) {
    with_checked_ctx(|ctx| {
        let (result, recording) = record(ctx, body);
        result?;
        let certificates: Vec<Certificate> = recording
            .steps()
            .into_iter()
            .filter_map(|step| match step {
                RecordedStep::Operation(step) => step.certificate,
                RecordedStep::Construction(_) => None,
            })
            .collect();
        assert_eq!(certificates.len(), 1);
        assert_eq!(
            check_certificate(ctx, &certificates[0])?,
            EvidenceLevel::CedarProved
        );
        Ok(())
    });
}

#[test]
fn a_recorded_gcd_carries_bezout_coefficients_that_check() {
    assert_certificate_proved(|ctx| {
        let (a, b) = (parse(ctx, "x**3-x"), parse(ctx, "x**2+x"));
        gcd(ctx, a, b)
    });
}

#[test]
fn a_recorded_factorization_multiplies_back() {
    assert_certificate_proved(|ctx| factor(ctx, parse(ctx, "x**2-4")));
}

#[test]
fn a_recorded_cancellation_carries_its_cofactors() {
    assert_certificate_proved(|ctx| cancel(ctx, parse(ctx, "(x**2-1)/(x**2+2*x+1)")));
}
