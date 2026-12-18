//! Successful diagnostics are not proofs, even with cofactors. Bad
//! witnesses and wrong answers must still be refuted.

use verin_checking::{RecordedStep, check_certificate, record};
use verin_kernel::*;

use crate::operations::groebner::{list, modulus};
use crate::support::*;

fn groebner_arguments(
    ctx: &Ctx<'_>,
    polynomials: &str,
    variables: &str,
    order: &str,
) -> Vec<Value> {
    vec![
        list(ctx, polynomials),
        list(ctx, variables),
        Value::Text(order.into()),
        modulus(None),
    ]
}

/// Records `operation(arguments)` and checks its one certificate.
fn certificate_level(
    operation: &'static str,
    arguments: impl Fn(&Ctx<'_>) -> Vec<Value>,
) -> EvidenceLevel {
    with_checked_ctx(|ctx| {
        let (result, recording) = record(ctx, |ctx| {
            let values = arguments(ctx);
            ctx.call_named(operation, &values)?;
            Ok::<Expr, Error>(parse(ctx, "0"))
        });
        result?;
        let certificates: Vec<Certificate> = recording
            .steps()
            .into_iter()
            .filter_map(|step| match step {
                RecordedStep::Operation(step) => step.certificate,
                RecordedStep::Construction(_) => None,
            })
            .collect();
        assert_eq!(certificates.len(), 1, "{operation}");
        let cites = &certificates[0].cites;
        for t in cites {
            assert!(verin_format::theorems::is_known_theorem(&t.0));
        }
        let cited = |name: &str| cites.iter().any(|t| t.0 == name);
        if operation != "reduce" {
            assert!(cited("Verin.Rules.groebnerBasisCertificate"));
            assert!(cited("Verin.Rules.buchbergerCriterion"));
        }
        assert_eq!(
            cited("Verin.Rules.idealMembershipCertificate"),
            operation == "is_in_ideal"
        );
        check_certificate(ctx, &certificates[0])
    })
}

fn assert_basis_inconclusive(order: &str) {
    let level = certificate_level("groebner_basis", |ctx| {
        groebner_arguments(ctx, "x*y - 2*y, 2*y**2 - x**2", "x, y", order)
    });
    assert_eq!(level, EvidenceLevel::Inconclusive, "{order}");
}

#[test]
fn recorded_lexicographic_bases_are_inconclusive_with_their_cofactors() {
    assert_basis_inconclusive("lexicographic");
}

#[test]
fn recorded_graded_bases_are_inconclusive_with_their_cofactors() {
    assert_basis_inconclusive("graded_reverse_lexicographic");
}

#[test]
fn recorded_bases_of_rational_inputs_are_inconclusive() {
    let level = certificate_level("groebner_basis", |ctx| {
        groebner_arguments(ctx, "x/2 + y, x*y - 1", "x, y", "lexicographic")
    });
    assert_eq!(level, EvidenceLevel::Inconclusive);
}

#[test]
fn recorded_reductions_are_inconclusive() {
    let reduce = certificate_level("reduce", |ctx| {
        vec![
            Value::Expr(parse(ctx, "x**2*y + x*y**2 + y**2")),
            list(ctx, "x*y - 1, y**2 - 1"),
            list(ctx, "x, y"),
            Value::Text("lexicographic".into()),
            Value::Nothing,
        ]
    });
    assert_eq!(reduce, EvidenceLevel::Inconclusive);
}

fn assert_membership_inconclusive(e: &str) {
    let membership = certificate_level("is_in_ideal", |ctx| {
        vec![
            Value::Expr(parse(ctx, e)),
            list(ctx, "x**2 + y**2 - 1, x - y"),
            list(ctx, "x, y"),
            Value::Nothing,
        ]
    });
    assert_eq!(membership, EvidenceLevel::Inconclusive, "{e}");
}

#[test]
fn recorded_membership_is_inconclusive() {
    assert_membership_inconclusive("2*y**2 - 1");
}

#[test]
fn recorded_non_membership_is_inconclusive() {
    assert_membership_inconclusive("y**2 - 1");
}

#[test]
fn recorded_dimension_is_inconclusive() {
    let dimension = certificate_level("is_zero_dimensional", |ctx| {
        vec![
            list(ctx, "x**2 + y**2 - 1, x*y - 2"),
            list(ctx, "x, y"),
            Value::Nothing,
        ]
    });
    assert_eq!(dimension, EvidenceLevel::Inconclusive);
}

/// The operation checker's verdict on `basis` as the result.
fn checked(ctx: &Ctx<'_>, polynomials: &str, basis: &str) -> Result<EvidenceLevel, Error> {
    let inputs = groebner_arguments(ctx, polynomials, "x, y", "lexicographic");
    let output = list(ctx, basis);
    let checker = ctx
        .registry()
        .checkers(ctx.operation("groebner_basis").unwrap())[0];
    checker(ctx, &inputs, &output)
}

fn refuted(result: Result<EvidenceLevel, Error>) -> bool {
    matches!(
        result,
        Err(Error {
            kind: ErrorKind::ClaimRefuted { .. },
            ..
        })
    )
}

const F: &str = "x*y - 2*y, 2*y**2 - x**2";

#[test]
fn the_operation_checker_confirms_what_it_can() {
    with_checked_ctx(|ctx| {
        // The right basis: both criteria hold, but without cofactors
        // `⟨G⟩ ⊆ ⟨F⟩` is not shown.
        let right = "x**2 - 2*y**2, x*y - 2*y, y**3 - 2*y";
        assert_eq!(checked(ctx, F, right)?, EvidenceLevel::Inconclusive);
        Ok(())
    });
}

#[test]
fn bases_missing_an_element_or_a_pair_are_refuted() {
    with_checked_ctx(|ctx| {
        let f = F;
        // A missing element: an input does not reduce to zero.
        assert!(refuted(checked(ctx, f, "x**2 - 2*y**2, y**3 - 2*y")));
        // Contains both inputs but is no Gröbner basis: S(x^2 - 2y^2,
        // xy - 2y) = 2xy - 2y^3 reduces to 4y - 2y^3, which does not reduce.
        assert!(refuted(checked(ctx, f, "x**2 - 2*y**2, x*y - 2*y")));
        Ok(())
    });
}

#[test]
fn unreduced_unnormalized_or_unsorted_bases_are_refuted() {
    with_checked_ctx(|ctx| {
        let f = F;
        // Not reduced: x*y^3 is divisible by the leading monomial x*y.
        assert!(refuted(checked(
            ctx,
            f,
            "x**2 - 2*y**2 + x*y**3 - 2*x*y, x*y - 2*y, y**3 - 2*y"
        )));
        // Not normalized, and not sorted.
        assert!(refuted(checked(
            ctx,
            f,
            "-x**2 + 2*y**2, x*y - 2*y, y**3 - 2*y"
        )));
        assert!(refuted(checked(
            ctx,
            f,
            "y**3 - 2*y, x**2 - 2*y**2, x*y - 2*y"
        )));
        Ok(())
    });
}

#[test]
fn wrong_cofactors_are_refuted() {
    with_checked_ctx(|ctx| {
        let tuple = |items: &[Expr]| ctx.construct_builtin(BuiltinFunction::Tuple, items);
        let f = [parse(ctx, "x - y"), parse(ctx, "y**2 - 1")];
        let basis = [parse(ctx, "x - y"), parse(ctx, "y**2 - 1")];
        let right = [
            tuple(&[parse(ctx, "1"), parse(ctx, "0")])?,
            tuple(&[parse(ctx, "0"), parse(ctx, "1")])?,
        ];
        let wrong = [
            tuple(&[parse(ctx, "1"), parse(ctx, "0")])?,
            tuple(&[parse(ctx, "0"), parse(ctx, "2")])?,
        ];
        let kind = ctx.registry().certificate_kind("groebner_basis").unwrap();
        let certificate = |cofactors: &[Expr]| -> Result<Certificate, Error> {
            let payload = vec![
                tuple(&f)?,
                tuple(&[parse(ctx, "x"), parse(ctx, "y")])?,
                ctx.integer(Integer::ZERO)?,
                ctx.integer(Integer::ZERO)?,
                tuple(&basis)?,
                tuple(cofactors)?,
            ];
            Ok(Certificate {
                kind,
                claim: tuple(&[payload[0], payload[1], payload[4]])?,
                payload,
                cites: Vec::new(),
            })
        };
        assert_eq!(
            check_certificate(ctx, &certificate(&right)?)?,
            EvidenceLevel::Inconclusive
        );
        assert!(refuted(check_certificate(ctx, &certificate(&wrong)?)));
        Ok(())
    });
}

#[test]
fn remainders_are_divided_again_and_wrong_ones_refuted() {
    with_checked_ctx(|ctx| {
        let inputs = vec![
            Value::Expr(parse(ctx, "x**2*y + x*y**2 + y**2")),
            list(ctx, "x*y - 1, y**2 - 1"),
            list(ctx, "x, y"),
            Value::Text("lexicographic".into()),
            Value::Nothing,
        ];
        let output = ctx.call_named("reduce", &inputs)?;
        let checker = ctx.registry().checkers(ctx.operation("reduce").unwrap())[0];
        assert_eq!(checker(ctx, &inputs, &output)?, EvidenceLevel::Inconclusive);
        let wrong = Value::Expr(parse(ctx, "x + y + 2"));
        let verdict = checker(ctx, &inputs, &wrong);
        assert!(refuted(verdict.clone()), "{verdict:?}");
        Ok(())
    });
}
